#!/usr/bin/env python3
"""Deterministic finite replay for the zero-slack proof. No floating point or packages."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import ceil, prod


def require(cond, where):
    if not cond:
        raise AssertionError(where)


def switch_lists():
    # Two arbitrarily chosen prediction words, one message bit. Allow an
    # adversary to choose the higher payoff separately on every switch vector.
    checked = 0
    for k in range(1, 5):
        words = []
        for bits in product((0, 1), repeat=2*k):
            pay = []
            for swap in product((0, 1), repeat=k):
                test = sum(bits[2*i+s] for i, s in enumerate(swap))
                pay.append(test - 2*(sum(bits)-test))
            require(sum(Q(3, 2)**z for z in pay) <= 2**k, ("potential", bits))
            words.append(pay)
        for a, b in combinations_with_replacement(words, 2):
            require(sum(map(max, a, b)) <= 4*2**k, ("one-bit", a, b))
            checked += 1
    print(f"Switch potential and adaptive one-bit lists through k=4: {checked} lists")


def support_words(weights, n):
    # Integer weights of the exact sets of points seen in n iid draws.
    # Invert the subset sums in increasing mask order.
    mass = {}
    for s in range(1 << len(weights)):
        sub = sum(w for i, w in enumerate(weights) if s >> i & 1)
        mass[s] = sub**n - sum(v for t, v in mass.items() if t & s == t)
    require(min(mass.values()) >= 0 and sum(mass.values()) == sum(weights)**n, "inversion")
    return mass


def sample_space(w, k):
    return [(s, prod(w[x] for x in s)) for s in product(range(len(w)), repeat=k)]


def finite_replay():
    # Relative to a fixed target, each hypothesis is its 3-bit error set.
    # Every family containing zero occurs. For the certificate experiment
    # take the target itself to be constant zero. A copies its first label.
    # C(x,y)=1 if some member separates x and y. This bounds the expected
    # loss for each member by pointwise domination for ANY marginal.
    families = events = masks = pairs = tests = endpoints = zeros = 0
    k, m = 3, 2
    N = 64*m*(m+1)**2
    for w in ((1, 1, 1), (1, 2, 4), (1, 1, 257)):
        W = sum(w)
        wt = [sum(v for i, v in enumerate(w) if g >> i & 1) for g in range(8)]
        draws, paired = sample_space(w, k), sample_space(w, 4)
        half, full = support_words(w, N), support_words(w, 2*N)
        for flags in range(1, 256, 2):
            H = [g for g in range(8) if flags >> g & 1]
            families += 1
            pick = [max((g for g in H if not (g & obs)), key=lambda g: (wt[g], g))
                    for obs in range(8)]
            z = [wt[g] for g in pick]
            C = [[int(any((g >> a ^ g >> b) & 1 for g in H)) for b in range(3)]
                 for a in range(3)]
            e_num = sum(w[a]*w[b]*C[a][b] for a, b in product(range(3), repeat=2))
            e = Q(e_num, W**2)
            if not e:
                zeros += 1
            for g in H:
                require(2*wt[g]*(W-wt[g]) <= e_num, "soundness at D")
                for h in H:
                    d0 = Q(wt[g ^ h], W)
                    require(d0*(1-d0)**m <= 2*e, "identical labels")
            # Check paired splitting with k=2, 2k=4.
            paired_errors = paired_cert = 0
            for s, count in paired:
                cap = sum(C[a][b] for a in s for b in s)
                paired_cert += count*cap
                err = 0
                for i, j in product((0, 1), repeat=2):
                    obs = (1 << s[i]) | (1 << s[2+j])
                    g = pick[obs]
                    err += ((g >> s[1-i]) & 1) + ((g >> s[3-j]) & 1)
                    pairs += 1
                require(Q(err, 4) <= 2*m+2 + Q(2*cap, 4), "paired pool")
                paired_errors += count*err
            ez = sum(v*z[o] for o, v in support_words(w, 2).items())
            require(Q(paired_errors, 4*W**4) == Q(2*ez, W**3), "ghost independence")
            require(Q(paired_cert, 16*W**4) <= e + Q(1, 4), "paired collision")
            # k real positions, each paired with one dummy. Enumerate every
            # nonempty-distance event. The selected g only sees the training mask.
            records = []
            for s, count in draws:
                cap = sum(C[a][b] for a in s for b in s)
                all_seen = sum(1 << x for x in set(s))
                err = 0
                for test in product((0, 1), repeat=k):
                    obs = sum(1 << x for x in {x for x, t in zip(s, test) if not t})
                    g = pick[obs]
                    require(not g & obs and wt[g] >= z[all_seen], "training subset")
                    err += sum(t * ((g >> x) & 1) for x, t in zip(s, test))
                    masks += 1
                require(Q(err, 2**k) <= 2*m+2 + Q(2*cap, k), "masked pool")
                records.append((z[all_seen], count, cap, err))
            # Worst possible full-sample risk and two-half upper bound,
            # without generating all sequences of length 2304.
            true_loss = sum(v*z[o] for o, v in full.items())
            two = sum(v*u*min(z[a], z[b]) for a, v in half.items() for b, u in half.items())
            require(true_loss <= two <= 64*e_num*W**(2*N-1), "two halves")
            endpoints += 1
            for t in sorted({wt[g] for g in H}):
                d = Q(t, W)
                inside = [(v, c, a) for risk, v, c, a in records if risk >= t]
                p = Q(sum(v for v, _, _ in inside), W**k)
                c = Q(sum(v*cap for v, cap, _ in inside), W**k*k*k)
                u = Q(sum(v*a for v, _, a in inside), W**k * 2**k)
                require(c <= e+p*Q(1, k), "gated collision")
                require(k*(p-(1-d))/2 <= u <= p*(2*m+2) + 2*k*c, "masked event")
                require(p/2 <= (1-d)/2+2*e+p*Q((m+1)**2, k), "masked estimate")
                end = sum(v for o, v in half.items() if z[o] >= t)
                require(t*end <= 32*e_num*W**(N-1), "weak endpoint")
                require(Q(end, W**N) <= p**(N//k), "independent blocks")
                events += 1
            tests += len(H)**2
    print(f"Three-point replay: {families} family/law pairs, {tests} ordered target pairs")
    print(f"Masked splits: {masks}  Paired splits: {pairs}  Event thresholds: {events}")
    print(f"Exact support inversion at N={N} and 2N={2*N}: {endpoints} endpoints, {zeros} zero certificates")


def two_points():
    # The full event forces all held-out values to be a. A fresh point
    # agrees with h1 only with probability q. Compare exact probabilities.
    points = [Q(0), Q(1, 2**100), Q(1, 257), Q(1, 2), Q(256, 257), Q(1)]
    visits = 0
    for q in points:
        for m in range(1, 9):
            cert = loss = Q(0)
            for xs in product(range(2), repeat=m):
                mass = q**xs.count(0) * (1-q)**xs.count(1)
                # The query labels identify h1 iff the sample contains b.
                cert += mass * int(not any(xs))
                if 1 not in xs:
                    loss += mass*(1-q)
                visits += 1
            require(cert == q**m and loss == (1-q)*cert <= cert, "two-point example")
            # The empirical certificate on the full event is always one.
            # Its contribution is q^k, including when k < m.
            for k in range(1, 10):
                p = q**k
                require(p <= cert + p*Q(m*(m-1), 2*k), "gated two-point test")
    print(f"Two-point example: {visits} samples, including q=0 and q=2^(-100)")


def amplification():
    # Boundary values from the proof and adversarially small positive e.
    counts = [0]*4
    for m in list(range(1, 33)) + [63, 127]:
        M = (m+1)**2
        N = 64*m*M
        vals = {Q(a, 128) for a in range(129)}
        vals.update({Q(1, 2*m), Q(1, 2*m)+Q(1, 2**20), 1-Q(1, 2**100)})
        for d in sorted(vals):
            floor = d*(1-d)**m/2
            for e in {floor, max(floor, d/32), max(floor, Q(1, 2**60)), Q(1)}:
                if d <= 32*e:
                    counts[0] += 1
                    continue
                if m*d <= Q(1, 2):
                    raise AssertionError("small distance incompatible with pair bound")
                if d <= Q(1, 2):
                    k, r = ceil(4*M/d), ceil(4*m*d)
                    p = (4*e + Q(M, k))/d
                    require(p <= Q(1, 2) and r*k <= N, "moderate size")
                    require(Q(1, 2)**r <= (1-d)**m, "moderate power")
                    counts[1] += 1
                else:
                    k, r = 32*M, 2*m
                    p = min((4*e+Q(M, k))/d, ((1-d)/2+2*e)/(Q(1, 2)-Q(M, k)))
                    require(p <= Q(3, 16) and r*k == N, "large size")
                    require(p*p <= max(1-d, e), "large square")
                    counts[2 + int(e > 1-d)] += 1
                require(d*p**r <= 2*e, "amplification")
    require(all(counts), "branch coverage")
    print("Scalar checks (trivial, moderate, large with 1-d >= e, large with 1-d < e):",
          *counts)


if __name__ == "__main__":
    switch_lists()
    finite_replay()
    two_points()
    amplification()
    print("PASS  All comparisons used integers or exact rational arithmetic.")
