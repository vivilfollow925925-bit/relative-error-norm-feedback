"""Finite instances of the uniform norm-feedback lower bound.

Run with Python 3.10+, mpmath, feedback.py and ramp.py in one directory.
Use --verbose for the two equivalent error margins at every step.
The short lists used here stay on the constant part of the simulated
profile. The rising profile is tested separately in feedback.py.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict

from mpmath import mp

import feedback
import ramp


mp.dps = 480
q, zero, one = mp.mpf, mp.zero, mp.one
tol = q("1e-155")
W, sigma, theta, tau = q(256), q(".75"), q(".001"), q(".99")
eta, xi, p, M = one/16384, one/200, q("1e-40"), q("2e21")
E, B, a, K = 1+eta**-2, 2*sigma, one/(2*W), M/p**2
s0, middle = W*p*K, eta*K
r, cosine = mp.sqrt(2), mp.sqrt(1-theta**2)
energy = feedback.energy

# Use one-based indices for the activation stages.
P = [a]
while P[-1] < B:
    P.append(min(B, mp.sqrt(q("1.8")*P[-1])))
J = len(P)-1
d, A, V, L, R = ([zero]*(J+2) for _ in range(5))
slacks = [2*tau*B-B**2-W**-2]
for j in range(J, 0, -1):
    d[j] = mp.sqrt(P[j]**2-P[j-1]**2)
    slacks.append(2*tau*(cosine*P[j-1]-theta*d[j])-P[j]**2-W**-2)
    A[j] = (d[j]+R[j+1])/(tau*theta)
    V[j] = A[j]+R[j+1]
    L[j] = 4*(B+V[j])
    R[j] = V[j]+L[j]


class Check:
    def __init__(self, verbose):
        self.verbose = verbose
        self.counts = Counter()
        self.margins = defaultdict(lambda: mp.inf)
        self.worst = zero

    def close(self, x, y, scale=zero):
        size = max(abs(x), abs(y), abs(scale))
        diff = abs(x-y)/size if size else zero
        self.worst = max(self.worst, diff)
        assert diff < tol, (mp.nstr(x, 24), mp.nstr(y, 24), mp.nstr(diff, 8))

    def le(self, x, y):
        if x > y:
            self.close(x, y)


def partition(h):
    """Return the selected case, prefix length and exact stage boundaries."""
    right = len(h)
    stages = {}
    for j in range(J, 0, -1):
        left, total = right, zero
        while left and total < A[j]/p:
            left -= 1
            total += h[left]
        if total < A[j]/p:
            assert mp.fsum(h) <= R[1]/p
            return "short", 0, {}
        if h[left] >= L[j]/p:
            assert mp.fsum(h[left+1:]) <= V[j]/p
            return f"jump-{j}", left+1, {}
        stages[j] = range(left, right)
        assert mp.fsum(h[left:]) <= R[j]/p
        right = left
    total = zero
    while right and total < middle:
        right -= 1
        total += h[right]
    if total >= middle and h[right] > 16*middle:
        return "jump-middle", right+1, {}
    assert total <= 17*middle and (not right or total >= middle)
    return "assembled", right, stages


class Product:
    """One fixed orthogonal sum. Reports are sparse until the full replay."""
    def __init__(self, n):
        self.x, self.caps = [], []
        self.reports = [{} for _ in range(n)]
        self.kind = [""]*n
        self.plane = None
        self.saturated = {}
        self.anchors = defaultdict(list)
        self.flat = self.add(zero, zero)

    def add(self, cap, pos=zero):
        self.x.append(pos)
        self.caps.append(cap)
        return len(self.x)-1

    def state(self, x, scale=one):
        g = [min(scale*c, max(zero, u)) for u, c in zip(x, self.caps)]
        if self.plane is not None:
            i = self.plane
            radius = mp.hypot(x[i], x[i+1])
            factor = min(one, r*scale/radius) if radius else one
            g[i:i+2] = [factor*x[i], factor*x[i+1]]
        # This identity holds both for the scalar caps and for the radial plane.
        return g, 2*mp.fdot(x, g)-energy(g)

    def twice_value(self, x, scale=one):
        """Evaluate the defining functions without any gradient information."""
        value = mp.fsum(max(zero, v)**2-max(zero, v-scale*c)**2
                        for v, c in zip(x, self.caps))
        if self.plane is not None:
            i = self.plane
            radius = mp.hypot(x[i], x[i+1])
            cap = scale*r
            value += radius**2 if radius <= cap else 2*cap*radius-cap**2
        return value

    def prefix(self, h, t, b, end, lam, ck):
        plateau = self.add(b, b)
        self.saturated[plateau] = 0
        self.plane = self.add(zero, r)
        self.add(zero)
        z = (r, zero)
        cost = zero
        charge = p*(b*b+2+E)
        for i in range(end):
            step, norm = h[i], t[i]
            after, v = feedback.plane_step(z, b, p, E, norm, step)
            sq = norm**2-v**2
            flat2 = sq/2 if step >= 2 else zero
            if step < 4*(1+charge/norm**2):
                radial = min(one, step)*sq/(2*r)
            else:
                radial = (norm**2+charge)/(2*r)
            radius = mp.hypot(*z)
            tangent = mp.sqrt(sq-flat2-radial**2)
            u = ((radial*z[0]-tangent*z[1])/radius,
                 (radial*z[1]+tangent*z[0])/radius)
            for k in (0, 1):
                ck.close(z[k]-step*u[k], after[k], r)
                self.anchors[i+1].append((self.plane+k, after[k]))
            if step >= 2:
                ck.le(norm/2, mp.sqrt(flat2))
            self.reports[i].update({plateau: v, self.plane: u[0],
                                    self.plane+1: u[1], self.flat: mp.sqrt(flat2)})
            self.kind[i] = "prefix"
            cost += step*v
            z = after
        self.x[plateau] += cost
        self.anchors[end].append((plateau, b))
        ck.le(2*b*cost, one/(4*lam))

    def inject(self, h, t, end):
        i = end-1
        assert h[i] >= 2 and h[i]/4 >= B/p+mp.fsum(h[end:])
        assert min(t[i:]) >= tau
        new = self.add(B/p)
        self.saturated[new] = end
        row = self.reports[i]
        assert row[self.flat] > one/4
        row[self.flat] = mp.sqrt(row[self.flat]**2-one/16)
        row[new] = -one/4
        self.kind[i] = "redirect"
        for k in range(end, len(h)):
            self.reports[k][new] = t[k]
            self.kind[k] = "after-jump"

    def bridge(self, h, t, start, end, ck):
        """Build one finite mesh and return its distinguished coordinates."""
        mesh = [s0+mp.fsum(h[i:end]) for i in range(start, end+1)]
        assert mesh[0] <= K/256
        coeff = {s: ramp.coefficients(s, K, p) for s in mesh}
        split = one/(2*s0)
        cuts = {zero, split}
        for s, (_, _, width) in coeff.items():
            cuts.update(((1-one/width)/s, one/s))
        nodes = ramp.quadrature(sorted(cuts), K, ck)
        assert len(nodes) <= 4*len(coeff)+2

        def positions(s):
            return [c*coeff[s][2]*max(zero, 1-s*z) for z, c in nodes]

        ids = [self.add(c, x) for (_, c), x in zip(nodes, positions(mesh[0]))]
        chosen = [k for k, (z, _) in zip(ids, nodes) if z < split]
        ck.close(energy(self.caps[k] for k in chosen), (a/p)**2)
        for k in chosen:
            self.saturated[k] = end
        for m, s in enumerate(mesh):
            i = start+m
            x = positions(s)
            g = [min(c, v) for (_, c), v in zip(nodes, x)]
            self.anchors[i].extend(zip(ids, x))
            ck.le(2*mp.fdot(x, g)-energy(g), 2*K)
            ck.le(energy(g), (K/s)**2)
            if i == start and start:
                ck.le(energy(g)+1, E)
            if i == end:
                for k, v in zip(ids, x):
                    if k in chosen:
                        ck.le(13*W**2*M/512, v/self.caps[k])
                break
            u = mesh[m+1]
            coef, slope, width = coeff[s]
            ck.close(s-u, h[i])
            if h[i]:
                y = [(v-w)/h[i] for v, w in zip(x, positions(u))]
            else:
                y = [c*s/K*(coef*(2-3*s*z)+slope*(1-s*z)) if s*z < 1 else zero
                     for z, c in nodes]
                ck.counts["repeated_mesh_steps"] += 1
            norm2, dot = energy(y), mp.fdot(g, y)
            ref2, refdot = ramp.report_integrals(s, u, K, p, width, coeff[u][2])
            ck.close(norm2, ref2)
            ck.close(dot, refdot)
            ck.le(norm2, (q(44)/256)**2)
            ck.le(1+p*energy(g), dot)
            self.reports[i].update(zip(ids, y))
            self.reports[i][self.flat] = mp.sqrt(t[i]**2-norm2)
            self.kind[i] = "middle"
        ck.counts["mesh_nodes"] += len(nodes)
        return chosen

    def ladder(self, h, t, stages, old, ck):
        for j, stage in sorted(stages.items()):
            new = self.add(d[j]/p)
            self.saturated[new] = stage.stop
            ck.close(energy(self.caps[k] for k in old), (P[j-1]/p)**2)
            for i in stage:
                self.reports[i].update({k: t[i]*cosine*self.caps[k]*p/P[j-1] for k in old})
                self.reports[i][new] = -theta*t[i]
                self.kind[i] = "stage"
            spare = theta*mp.fsum(h[i]*t[i] for i in stage)
            ck.le((d[j]+R[j+1])/p, spare)
            self.anchors[stage.stop].append((new, spare))
            old.append(new)
        ck.close(energy(self.caps[k] for k in old), (B/p)**2)

    def fill(self, bound, ck):
        _, before = self.state(self.x)
        extra = bound-before
        assert extra > 0
        cap = min(one, mp.sqrt(extra))
        self.saturated[self.add(cap, (extra+cap**2)/(2*cap))] = 0
        ck.close(self.state(self.x)[1], bound)

    def replay(self, h, t, bound, scale, D, feed, policy, ck):
        """Advance two copies independently, before and after dilation."""
        x = list(self.x)
        scaled = [scale*v for v in x]
        history = []
        for i in range(len(h)+1):
            g, value = self.state(x)
            gs, scaled_value = self.state(scaled, scale)
            if i == 0:
                ck.close(value, bound)
                ck.close(scaled_value, D)
            ck.close(value, self.twice_value(x))
            ck.close(scaled_value, self.twice_value(scaled, scale))
            ck.close(scaled_value, scale**2*value)
            for k, (u, v) in enumerate(zip(gs, g)):
                ck.close(u, scale*v, scale)
                ck.close(scaled[k], scale*x[k], scale*max(one, self.caps[k]))
            for k, start in self.saturated.items():
                if i >= start:
                    ck.le(self.caps[k], x[k])
                    ck.close(g[k], self.caps[k])
            for k, expected in self.anchors[i]:
                ck.close(x[k], expected, max(one, self.caps[k]))
            if self.plane is not None:
                ck.le(r, mp.hypot(x[self.plane], x[self.plane+1]))
            G = energy(g)
            if i == len(h):
                ck.le((B/p)**2, G)
                ck.close(energy(gs)/D, G/bound)
                ck.le(B**2/(p**2*bound), energy(gs)/D)
                break
            kind = self.kind[i]
            assert kind
            if kind in ("prefix", "redirect"):
                ck.le(energy(g[self.plane+2:]), E)
            y = [self.reports[i].get(k, zero) for k in range(len(x))]
            ys = [scale*v for v in y]
            ck.close(energy(y), t[i]**2)
            history.append(energy(ys))
            ck.close(history[-1], feed[i])
            assert policy(history) == h[i]
            direct = (1-p)*G-energy(u-v for u, v in zip(g, y))
            expanded = 2*mp.fdot(g, y)-energy(y)-p*G
            scaled_margin = (1-p)*energy(gs)-energy(u-v for u, v in zip(gs, ys))
            assert min(direct, expanded, scaled_margin) > 0
            ck.close(direct, expanded)
            ck.close(scaled_margin, scale**2*expanded)
            ck.margins[kind] = min(ck.margins[kind], direct)
            ck.counts["steps"] += 1
            ck.counts["zero_steps"] += int(h[i] == 0)
            if ck.verbose:
                print(f"{i:3d} {kind:11}", *(mp.nstr(v, 12) for v in
                                              (h[i], direct, expanded, scaled_margin)))
            x = [v-h[i]*u for v, u in zip(x, y)]
            scaled = [v-h[i]*u for v, u in zip(scaled, ys)]
        ck.counts["coordinates"] += len(x)


def instance(steps, expected, alpha, rho, ck):
    n = len(steps)
    D0 = one if rho == mp.inf else q(7)
    factor = 32*(6+E)/alpha**3
    q0 = max((factor*p)**2, 1/rho)
    l0, c, profile = feedback.profile(alpha, q0)
    lam = min(xi/K, c/n)
    C = 4/alpha**2+2+2*M+M/(4*xi)+B**2+2*B*R[1]
    bound = C/p**2+n/(4*c)

    def policy(history):
        # A deterministic rule defined also off the simulated transcript.
        if 0 < history[-1] < 1 and history[0]/2 <= history[-1] <= 2*history[0]:
            return steps[len(history)-1]
        return zero

    h, feed, profile_values, s = [], [], [], zero
    for _ in range(n):
        profile_values.append(profile(s))
        feed.append(D0*profile_values[-1]/(bound*q0))
        h.append(policy(feed))
        s += lam*min(one, 4*h[-1])
    star = profile(s)
    assert h == steps and s <= l0 and star == q0
    x = star**(one/8)
    b = 2/(alpha*x)
    t = [mp.sqrt(v/star) for v in profile_values]
    charge = p*(b**2+2+E)
    assert 16*c*charge <= alpha*x/16 and 16*charge <= min(t)
    assert p*(b*b+3) <= 1 and min(slacks) > p+p*p*(b*b+3)
    assert all(u == one for u in t)
    case, end, stages = partition(h)
    assert case == expected, (case, expected)
    prod = Product(n)
    if end:
        prod.prefix(h, t, b, end, lam, ck)
    if case == "short":
        k = prod.add(B/p, (B+R[1])/p)
        prod.saturated[k] = 0
        for i in range(n):
            prod.reports[i][k] = t[i]
            prod.kind[i] = "short"
    elif case.startswith("jump"):
        prod.inject(h, t, end)
    else:
        assert min(t[end:]) >= tau
        old = prod.bridge(h, t, end, stages[1].start, ck)
        prod.ladder(h, t, stages, old, ck)
        if end:
            ck.counts["complete_products"] += 1
    prod.fill(bound, ck)
    D = D0*star/q0
    ck.le(D0, D)
    ck.le(D, rho*D0)
    scale = mp.sqrt(D0*star/(bound*q0))
    prod.replay(h, t, bound, scale, D, feed, policy, ck)
    ck.counts["instances"] += 1
    ck.counts[case] += 1


def cases():
    """Probe all crossing tests, with exact equalities and their two sides."""
    tiny = q("1e-42")
    prefix = [zero, one/5, one/2, one, q(2), q(3), q("1e121"), q(4), q(5)]
    stages = [A[j]/p for j in range(1, J+1)]
    split = [u for total in stages for u in (total/3, zero, total*9/10, zero)]
    yield "all zero", "short", [zero]*8
    yield "incomplete first", "short", [stages[0]*(1-tiny), *stages[1:]]
    yield "incomplete last", "short", [q("1e12"), zero]
    yield "empty middle", "assembled", stages
    yield "collapsed middle", "assembled", [zero, zero, *split]
    yield "short middle", "assembled", [middle*(1-tiny), zero, *stages]
    yield "exact middle", "assembled", [middle, *stages]
    yield "full", "assembled", [
        *prefix, 3*middle/4, middle/2, zero, 2*s0, one, q("1e-24"), zero, *split]
    for j in range(1, J+1):
        idx = j-1
        for sign in (-1, 0, 1):
            step = L[j]/p*(1+sign*tiny)
            case = "assembled" if sign < 0 else f"jump-{j}"
            yield f"stage {j} side {sign}", case, [
                *prefix, middle, *stages[:idx], step, stages[idx]/2, zero, *stages[j:]]
    for sign in (-1, 0, 1):
        case = "jump-middle" if sign > 0 else "assembled"
        yield f"middle side {sign}", case, [
            *prefix, 16*middle*(1+sign*tiny), middle*(1-tiny), zero, *split]
    yield "last jump", f"jump-{J}", [q("1e160")]
    yield "middle overshoot", "jump-middle", [q("1e180"), zero, *stages]


def run(verbose):
    assert J == 6 and min(slacks) > 0
    assert 13*W**2*M/512 >= 1+R[1]/a
    assert s0+17*middle <= K/256 and (B+R[1])/p <= middle
    assert mp.exp(-xi*(1+72*eta)) >= tau
    ck = Check(verbose)
    if verbose:
        print("Index phase step direct_margin expanded_margin dilated_margin")
    for alpha, rho in [(one, one), (one/4, q(17)), (one, mp.inf)]:
        for name, case, steps in cases():
            if verbose:
                print(name, "alpha", alpha, "rho", rho)
            try:
                instance(steps, case, alpha, rho, ck)
            except Exception:
                print("Failing case", name, "alpha", alpha, "rho", rho)
                raise
    assert set(ck.margins) == {"short", "prefix", "redirect", "after-jump", "middle", "stage"}
    assert all(ck.counts[k] for k in ("complete_products", "zero_steps", "repeated_mesh_steps"))
    print("PASS", dict(ck.counts))
    print("Decimal precision", mp.dps, "scaled tolerance", mp.nstr(tol, 3))
    print("Maximum scaled discrepancy", mp.nstr(ck.worst, 12))
    print("Stage count", J, "R1", mp.nstr(R[1], 12), "M", mp.nstr(M, 5))
    print("Minimum pre-perturbation slack", mp.nstr(min(slacks), 12))
    print("Minimum normalized error margins by phase")
    for name, margin in sorted(ck.margins.items()):
        print(name, mp.nstr(margin, 12))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--verbose", action="store_true", help="Print all step margins.")
    run(parser.parse_args().verbose)
