"""Norm-feedback stopping tests and unbudgeted radial Huber prefixes.

Run with Python 3.10+ and mpmath. The upper checks use true gradients on
separable smooth convex objectives. The lower checks simulate squared norms
first, then realize the reports on a plateau, a plane and a flat coordinate.
"""

from argparse import ArgumentParser
from collections import Counter
from random import Random

from mpmath import mp


mp.dps = 120
q, one, zero = mp.mpf, mp.one, mp.zero
tol = q("1e-65")
counts = Counter()
charges = []
stops = []


def le(a, b, scale=zero):
    assert a <= b+tol*max(abs(a), abs(b), scale), (mp.nstr(a, 25), mp.nstr(b, 25))


def eq(a, b, scale=zero):
    le(a, b, scale)
    le(b, a, scale)


def energy(x):
    return mp.fsum(y*y for y in x)


def stopping(delta, n, rho, initial, kind, mode, rng):
    """Use a sum of capped quadratics, with a controllable initial gap."""
    eps, d = 1-delta, 1+delta
    h = one/d
    x = list(map(q, initial))
    caps = [one, q(5), q(1000)]
    curvature = [one, one/32, one/1000]

    def state():
        g = [max(-c, min(c, k*v)) for c, k, v in zip(caps, curvature, x)]
        F = mp.fsum(v*u-u*u/(2*k) for v, u, k in zip(x, g, curvature))
        return g, F

    D = 2*state()[1]
    if not D:
        D = one  # strict lower bound below the minimum
    if kind == "known":
        D0 = D/rho**(q(mode)/3)
        le(D0, D)
        le(D, rho*D0)
        a = mp.expm1((1+mp.log(rho))/n)
        start, floor = 0, d*d*D0
    else:
        a = mp.expm1((1+2*mp.log1p(4*d/eps))/(n-2))
        start, floor = int(mp.ceil(1/a)), zero
        assert 1 <= start < n
    S = zero
    for i in range(n):
        g, F = state()
        G = energy(g)
        if mode < 2:
            y = [(eps if mode == 0 else d)*u for u in g]
        else:
            e = [q(rng.randrange(-999, 1000)) for _ in g]
            scale = delta*mp.sqrt(G/energy(e))
            y = [u+scale*v for u, v in zip(g, e)]
        Q = energy(y)
        le(energy([u-v for u, v in zip(y, g)]), delta**2*G, G)
        if i >= start and Q <= a*max(floor, S):
            le((h*eps)**2*G, a*D)
            stops.append((h*eps)**2*G/(a*D))
            counts[kind+"_hits"] += 1
            return
        x = [v-h*u for v, u in zip(x, y)]
        le(h*h*Q, 2*(F-state()[1]), D)
        S += Q
        le(h*h*S, D)
    raise AssertionError(("no hit", kind, delta, n, rho, mode))


def upper_checks(rng):
    initial = [(0, 0, 0), (1, 0, 0), (10000, 0, 0), (3, -200, 700)]
    for delta in map(q, ("0", ".01", ".5", ".99", ".999999999999")):
        for n in (1, 2, 3, 4, 17, 81):
            for mode in range(4):
                for rho in map(q, ("1", "1.0000001", "17", "1e6")):
                    stopping(delta, n, rho, initial[(mode+n) % 4], "known", mode, rng)
                if n >= 3:
                    for x in initial:
                        stopping(delta, n, one, x, "unknown", mode, rng)
    # Scalar no-hit certificates, also at horizons too large to simulate.
    for n in (1, 2, 3, 5, 20, 200, 10000, 10**9):
        for rho in map(q, ("1", "1.01", "10", "1e30")):
            a = mp.expm1((1+mp.log(rho))/n)
            m = int(mp.ceil(1/a))
            assert m <= n
            le(rho, m*a*(1+a)**(n-m))
        if n >= 3:
            for ratio in map(q, ("1", "3", "127", "1e20")):
                a = mp.expm1((1+2*mp.log1p(4*ratio))/(n-2))
                m = int(mp.ceil(1/a))
                assert m < n
                le(1+2*ratio*(mp.sqrt(1+a)+1)/mp.sqrt(m*a),
                   (1+a)**(q(n-m)/2))


def profile(alpha, q0):
    y0 = q0**(one/8)
    l0 = 1-4*alpha*y0/9
    c = l0-mp.log(q0)-4*alpha*(1-y0)

    def value(s):
        if s <= l0:
            return q0
        le(s, c)
        if s >= c:
            return one
        # Invert in log coordinates. The derivative stays between 1/2 and 1.
        z = zero
        for _ in range(24):
            y = y0*mp.exp(z/8)
            step = (l0+z-4*alpha*(y-y0)-s)/(1-alpha*y/2)
            z -= step
            if abs(step) < q("1e-100"):
                break
        Q = q0*mp.exp(z)
        eq(l0+mp.log(Q/q0)-4*alpha*(Q**(one/8)-y0), s)
        le(q0, Q)
        le(Q, one)
        return Q
    return l0, c, value


def plane_step(z, b, p, E, t, h):
    """Construct the actual two-dimensional report, including its tangent."""
    r = mp.sqrt(2)
    R = mp.sqrt(energy(z))
    le(r, R)
    C = b*b+2+E
    P = p*C
    le(P, t/16)
    H = 4*(1+P/(t*t))
    if h < H:
        a = min(one, h)
        v = ((1-a)*t*t+P)/(2*b-1)
        s = t*t-v*v
        plane_sq = s if h < 2 else s/2
        radial = a*s/(2*r)
        counts["short"] += 1
    else:
        v = zero
        s = t*t
        plane_sq = s/2
        radial = (t*t+P)/(2*r)
        counts["long"] += 1
    flat = mp.sqrt(s-plane_sq)
    tangent = mp.sqrt(plane_sq-radial**2)
    e, f = z[0]/R, z[1]/R
    u = (radial*e-tangent*f, radial*f+tangent*e)
    g = (b, r*e, r*f, zero, mp.sqrt(E))
    y = (v, *u, flat, zero)
    eq(energy(y), t*t)
    eq(energy(g), C)
    le(t*t+P, 2*mp.fdot(g, y))
    le(energy([a-bb for a, bb in zip(g, y)]), (1-p)*energy(g))
    if h >= 2:
        le(t/2, flat)
        eq(energy((v, *u, mp.sqrt(flat*flat-(t/2)**2), t/2)), t*t)
    after = tuple(x-h*yj for x, yj in zip(z, u))
    le(2, energy(after))
    if energy(after) < R*R*(1-tol):
        counts["radius_decreases"] += 1
    w = min(one, 4*h)
    le(2*b*h*v, 2*b/(2*b-1)*w*(t*t/4+4*P+4*P*P/(t*t)))
    return after, v


def prefix(alpha, E, p, rho, n, factor, policy):
    A = 32*(6+E)/alpha**3
    q0 = max((A*p)**2, 1/rho)
    assert 0 < q0 <= 1
    l0, c, value = profile(alpha, q0)
    lam = factor*min(one, c/n)
    # Reserve one unit for a frozen cap. Fix the scale before simulation.
    D0 = q(7)
    Dbar = 4/(alpha**2*mp.sqrt(A*p))+2+E+one/(4*lam)
    feed = D0/(Dbar*q0)
    s = zero
    Q, hs = [], []
    for i in range(n):
        Q.append(value(s))
        h = policy(i, feed*Q[-1])
        assert h >= 0
        hs.append(h)
        s += lam*min(one, 4*h)
    star = value(s)
    x = star**(one/8)
    b = 2/(alpha*x)
    P = p*(b*b+2+E)
    le(16*c*P, alpha*x/16)
    le(P*P*star/q0, alpha**2*x**4/1024)
    ts = [mp.sqrt(y/star) for y in Q]
    weights = [min(one, 4*h) for h in hs]
    increasing = lam*mp.fsum(w*t*t for w, t in zip(weights, ts))
    decreasing = lam*mp.fsum(w/(t*t) for w, t in zip(weights, ts))
    if s <= l0:
        eq(star, q0)
        eq(increasing, s)
        eq(decreasing, s)
        counts["flat_paths"] += 1
    else:
        counts["rising_paths"] += 1
        exact = ((l0*q0+star-q0)-4*alpha*(star*x-q0**(q(9)/8))/9)/star
        eq(exact, 1-4*alpha*x/9)
        le(increasing, exact)
        inv = star*(l0/q0+1/q0-1/star-4*alpha/7*(q0**(-q(7)/8)-star**(-q(7)/8)))
        le(inv, decreasing)
        le(decreasing, inv+lam*(star/q0-1))
    le(increasing, 1-4*alpha*x/9)
    le(decreasing, (2+lam)*star/q0)
    kb = 2*b/(2*b-1)
    total = increasing+16*s*P+16*P**2*decreasing
    le(total, 1/kb)

    z = (mp.sqrt(2), zero)
    displacement = zero
    costs = []
    tail = s
    for i, (t, h, w) in enumerate(zip(ts, hs, weights)):
        eq(t*t*star, Q[i])
        le(mp.exp(-tail), t)
        tail -= lam*w
        z, v = plane_step(z, b, p, E, t, h)
        displacement += h*v
        costs.append(h*v)
        le(2*b*displacement, one/(4*lam))
    charge = 2*b*displacement
    initial = b*b+charge+2+(E-1)
    extra = Dbar-initial
    assert extra > 0
    cap = min(one, mp.sqrt(extra))
    pos = (extra+cap*cap)/(2*cap)
    le(cap, pos)
    eq(initial+2*cap*pos-cap*cap, Dbar)
    dilation2 = feed*star
    le(D0, dilation2*Dbar)
    le(dilation2*Dbar, rho*D0)
    for i, t in enumerate(ts):
        eq(dilation2*t*t, feed*Q[i])
        eq(policy(i, dilation2*t*t), hs[i])
    position = b+displacement
    eq(2*b*position-b*b, b*b+charge)
    for step in costs:
        position -= step
        le(b, position)
    eq(position, b)
    le(4*lam*charge/kb, total)
    charges.append(4*lam*charge)
    counts["prefixes"] += 1


def run(seed, trials):
    rng = Random(seed)
    upper_checks(rng)
    for t in map(q, ("1", ".7", ".01", "1e-30")):
        b, E = q(2), q(7)
        p = t/(16*(b*b+2+E))
        H = 4*(1+1/(16*t))
        z = (mp.sqrt(2), zero)
        for h in [zero, q(".5"), one, q(2), H*(1-q("1e-30")), H,
                  H*(1+q("1e-30")), q("1e35"), *([H]*12), *([one]*40)]:
            z, _ = plane_step(z, b, p, E, t, h)
        # For a large initial radius the long branch can also reduce it.
        z = (q(100), zero)
        plane_step(z, b, p, E, t, H)
    schedules = [[zero], [one/2], [q("1e30"), zero, one, q(7), one/5]]
    for alpha in map(q, ("1", ".25", ".01")):
        for rho in map(q, ("1", "1.00001", "1e3", "1e100")):
            for seq in schedules:
                prefix(alpha, q(268435456), q("1e-24"), rho, 40, one,
                       lambda i, Q: seq[i % len(seq)])
    for _ in range(trials):
        alpha = q(rng.randint(1, 100))/100
        E = q(rng.choice([1, 2, 268435456]))
        p = q(10)**(-rng.randint(28, 44))
        rho = q(10)**rng.randint(0, 110)
        n = rng.randint(1, 95)
        seq = [q(rng.randrange(1000))/1000 * q(10)**rng.randint(-5, 14) for _ in range(n)]
        prefix(alpha, E, p, rho, n, q(rng.randint(1, 10))/10,
               lambda i, Q: seq[i] if Q < one/4 else one/2)
    assert counts["radius_decreases"] and counts["long"] and counts["rising_paths"]
    print("PASS", dict(counts), "seed", seed)
    print("Decimal precision", mp.dps, "scaled tolerance", mp.nstr(tol, 3))
    print("Maximum stopping-bound ratio", mp.nstr(max(stops), 12))
    print("Maximum charge multiplied by four lambda", mp.nstr(max(charges), 12))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=731)
    parser.add_argument("--trials", type=int, default=60)
    args = parser.parse_args()
    run(args.seed, args.trials)
