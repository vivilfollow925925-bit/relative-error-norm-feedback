"""Finite-coordinate checks for the increasing-gradient path.

Run with Python 3.10+ and mpmath. The finite trajectory uses the two interior
nodes on each cell of one common mesh. Separate closed forms check both state
energies. A piecewise cubic integral checks both quadratic report statistics.
All updates are performed on the physical, mass-scaled Huber coordinates.
"""

import argparse
from collections import Counter
from random import Random

from mpmath import mp


mp.dps = 210
q, zero, one = mp.mpf, mp.zero, mp.one
tol = q("1e-90")


class Audit:
    def __init__(self):
        self.counts = Counter()
        self.worst = zero
        self.max_norm = zero
        self.min_relative_slack = mp.inf
        self.max_objective_ratio = zero
        self.min_step_ratio = one
        self.max_step_ratio = one

    def close(self, a, b, scale=zero):
        size = max(abs(a), abs(b), abs(scale))
        err = abs(a-b) / size if size else zero
        self.worst = max(self.worst, err)
        if err > tol:
            raise AssertionError(("identity", mp.nstr(a, 30), mp.nstr(b, 30),
                                  "scaled error", mp.nstr(err, 10)))

    def le(self, a, b, scale=zero):
        if a > b:
            self.close(a, b, scale)


def coefficients(s, K, p):
    A = one/16 + 3*s/K - 3*p*K/s
    sAp = 3*s/K + 3*p*K/s
    return A, sAp, s*s*A/K


def quadrature(cuts, K, check):
    """Match mass and moments in z=1/T. Use local coordinates for thin cells."""
    nodes = []
    for l, r in zip(cuts, cuts[1:]):
        width = r-l
        mass = K*K*width*(r+l)
        # The density of w=(z-l)/(r-l) is proportional to l+width*w.
        mean = (l/2+width/3)/(l+width/2)
        var = (l/3+width/4)/(l+width/2) - mean*mean
        assert 0 < var < mean*(1-mean)
        x = (mean + var/(1-mean))/2
        y = var/x
        pair = [(l+width*(mean-x), mp.sqrt(mass*y/(x+y))),
                (l+width*(mean+y), mp.sqrt(mass*x/(x+y)))]
        assert l < pair[0][0] < pair[1][0] < r
        assert min(c for _, c in pair) > 0
        for j in (0, 1, 2):
            check.close(mp.fsum(c*c*z**j for z, c in pair),
                        2*K*K*(r**(j+2)-l**(j+2))/(j+2))
        nodes.extend(pair)
    return nodes


def report_integrals(s, u, K, p, B, Bu):
    """Independent reference using a factored polynomial divided difference.

    After multiplication by the density 2 K^2 z, the relevant polynomials
    have degree at most three. Simpson's formula is exact on each piece.
    The value at a derivative discontinuity is taken from inside the piece.
    """
    slope = (s+u)/(16*K) + 3*(s*s+s*u+u*u)/(K*K) - 3*p
    sat, end = (1-one/B)/s, one/s

    def old(z):
        return slope*(1-s*z)-Bu*z

    def integral(l, r, f):
        m = (l+r)/2
        return (K*K/3)*(r-l)*(l*f(l)+4*m*f(m)+r*f(r))

    norm2 = integral(zero, end, lambda z: old(z)**2)
    dot = integral(zero, sat, old)
    dot += integral(sat, end, lambda z: old(z)*B*(1-s*z))
    if u < s:
        norm2 += integral(end, one/u, lambda z: (Bu*(1-u*z)/(s-u))**2)
    return norm2, dot


def check_path(W, M, p, mesh, audit):
    K = M/(p*p)
    s0 = W*p*K
    assert W >= 256 and M >= 1 and 0 < p < 1
    assert mesh and mesh[-1] == s0
    assert all(u <= s for s, u in zip(mesh, mesh[1:]))
    audit.le(mesh[0], K/256)
    data = {s: coefficients(s, K, p) for s in mesh}
    cuts = {zero, one/(2*s0)}
    for s, (A, sAp, B) in data.items():
        audit.le(q(13)/256, A)
        audit.le(A, q(19)/256)
        audit.le(zero, sAp)
        audit.le(sAp, q(6)/256)
        assert B > 1
        cuts.update(((1-one/B)/s, one/s))
    nodes = quadrature(sorted(cuts), K, audit)
    assert len(nodes) <= 4*len(data)+2
    audit.close(mp.fsum(c*c for _, c in nodes), (K/s0)**2)
    audit.counts["paths"] += 1
    audit.counts["coordinates"] += len(nodes)

    x = [c*data[mesh[0]][2]*max(zero, 1-mesh[0]*z) for z, c in nodes]
    for i, s in enumerate(mesh):
        A, sAp, B = data[s]
        # Recompute the Huber objective and gradient at the propagated state.
        grad = [min(c, max(zero, a)) for a, (_, c) in zip(x, nodes)]
        F = mp.fsum(a*g-g*g/2 for a, g in zip(x, grad))
        G = mp.fsum(g*g for g in grad)
        mass = (K/s)**2
        # Integrate in w=s/T on the two branches split at 1-1/B.
        audit.close(F, mass*(B/3-one/2+one/(3*B)-one/(12*B*B)))
        audit.close(G, mass*(1-4/(3*B)+one/(2*B*B)))
        audit.close(mp.fsum(c*a for a, (_, c) in zip(x, nodes)), K*A/3)
        audit.le(F, K*A/3)
        audit.le(F, K)
        audit.le(G, mass)
        audit.max_objective_ratio = max(audit.max_objective_ratio, F/K)
        audit.counts["states"] += 1
        if i+1 == len(mesh):
            break

        u = mesh[i+1]
        h = s-u
        Bu = data[u][2]
        if h == 0:
            audit.counts["repetitions"] += 1
        else:
            audit.counts["positive_steps"] += 1
            audit.min_step_ratio = min(audit.min_step_ratio, h/s)
            audit.max_step_ratio = max(audit.max_step_ratio, s/u)
            if u <= s/2:
                audit.counts["large_jumps"] += 1
            if h/s <= q("1e-50"):
                audit.counts["tiny_steps"] += 1

        report = []
        for j, (z, c) in enumerate(nodes):
            xs = B*max(zero, 1-s*z)
            xu = Bu*max(zero, 1-u*z)
            if h:
                y = c*(xs-xu)/h
            elif s*z < 1:
                y = c*s/K*(A*(2-3*s*z)+sAp*(1-s*z))
            else:
                y = zero
            audit.le(abs(y), c*s*44/(K*256))
            # This pointwise sign test is stronger than its integrated version.
            if xs < 1:
                audit.le(y, zero, c*s/K)
            audit.le(c*y, grad[j]*y, c*c*s/K)
            x[j] -= h*y
            audit.close(x[j], c*xu, c)
            report.append(y)

        norm2 = mp.fsum(y*y for y in report)
        dot = mp.fsum(g*y for g, y in zip(grad, report))
        weighted = mp.fsum(c*y for (_, c), y in zip(nodes, report))
        refnorm2, refdot = report_integrals(s, u, K, p, B, Bu)
        audit.close(norm2, refnorm2)
        audit.close(dot, refdot)
        audit.close(weighted, 1+p*K*K/(s*u))
        audit.le(norm2, (q(44)/256)**2)
        audit.le(weighted, dot)
        audit.le(1+p*G, dot)
        audit.max_norm = max(audit.max_norm, mp.sqrt(norm2))
        audit.min_relative_slack = min(audit.min_relative_slack, dot/(1+p*G)-1)
        audit.counts["coordinate_updates"] += len(nodes)

    tail = [(a, c, g) for a, (z, c), g in zip(x, nodes, grad) if z < one/(2*s0)]
    assert tail
    for a, c, g in tail:
        audit.le(13*W*W*M/512, a/c)
        audit.close(g, c)
    audit.close(mp.sqrt(mp.fsum(g*g for _, _, g in tail)), one/(2*W*p))


def cases(seed, trials):
    """Specify the mesh as multiples of s0. The available ratio is K/(256*s0)."""
    rng = Random(seed)
    tiny = q("1e-72")
    yield "singleton", q(256), one, one, [one]
    yield "collapsed", q(256), one, one, [one]*5
    yield "nearby", q(256), one, 1+tiny, [1+tiny, 1+tiny/2, one, one]
    for offset in (-tiny, zero, tiny):
        yield "half-step", q(256), one, q(4), [q(4), 2+offset, 1+tiny, one]
    yield "jump", q(513), q("3.75"), q("1e12"), [q("1e12"), one]
    yield "uneven", q("310.75"), q("17.125"), q("1e8"), [
        q("1e8"), q(938), q(938), q(937), q("2.1"), q(2), 2-tiny, one]
    yield "scales", q("16384.5"), q("1e6"), q("1e10"), [
        q(10)**i for i in range(10, -1, -1)]
    yield "reserve", q(32768), q("1e36"), q("1e9"), [
        q("1e9"), q("1e9"), q(8), q(3), q(2), one, one]
    # Place two zero breakpoints on opposite sides of the last saturation cut.
    W, M, bound = q("512.5"), q("1.25"), q(8)
    B0 = W*W*M*(one/16 + 3/(256*bound) - 3/W)
    z0 = 1-one/B0
    yield "adjacent-cuts", W, M, bound, [q(4), one/(z0-tiny), one/(z0+tiny), one]
    yield "uniform", q(512), q(13), q(3), [1+q(i)/16 for i in range(32, -1, -1)]
    for trial in range(trials):
        W = 256+q(rng.randrange(2**18))/32
        M = 1+q(rng.randrange(10**6))/113
        bound = q(10)**rng.randint(1, 11)
        ratios = [one, bound]
        for _ in range(rng.randint(4, 20)):
            r = bound**(q(rng.randint(1, 99999))/100000)
            ratios.append(r)
            draw = rng.randrange(6)
            if draw == 0:
                ratios.append(r)
            elif draw == 1:
                ratios.append(r*(1+q(10)**(-rng.randint(52, 72))))
        yield f"random-{trial}", W, M, bound, sorted(ratios, reverse=True)


def run(seed, trials):
    audit = Audit()
    for name, W, M, bound, ratios in cases(seed, trials):
        p = one/(256*W*bound)
        K = M/(p*p)
        s0 = W*p*K
        try:
            check_path(W, M, p, [s0*r for r in ratios], audit)
        except AssertionError:
            print("Failing case", name, "seed", seed, "W", W, "M", M, "p", p)
            raise
    assert all(audit.counts[k] for k in ("repetitions", "large_jumps", "tiny_steps"))
    print("PASS", dict(audit.counts), "seed", seed)
    print("Decimal precision", mp.dps, "scaled tolerance", mp.nstr(tol, 4))
    print("Maximum scaled discrepancy", mp.nstr(audit.worst, 12))
    print("Largest objective divided by K", mp.nstr(audit.max_objective_ratio, 12))
    print("Largest report norm", mp.nstr(audit.max_norm, 12))
    print("Smallest relative slack in the inner product", mp.nstr(audit.min_relative_slack, 12))
    print("Smallest positive relative step", mp.nstr(audit.min_step_ratio, 12))
    print("Largest ratio of consecutive times", mp.nstr(audit.max_step_ratio, 12))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=731)
    parser.add_argument("--trials", type=int, default=100)
    args = parser.parse_args()
    if args.trials < 0:
        parser.error("--trials must be nonnegative")
    run(args.seed, args.trials)
