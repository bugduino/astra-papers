"""Finite exact checks for the sampling/profiling lemmas of the rank sampling tree.

We vary b, q, and J independently of the asymptotic parameter tuning.
Root entries are bit vectors, all sets of positions are bit masks.
All probabilities and costs below use integers or fractions.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

ROWS = (1, 2, 3, 4, 8, 16, 24, 1)
DRAWS = tuple(product(range(4), repeat=2))  # k=2, J=2, four chunks
N = len(DRAWS)


def rank(mask):
    pivots = {}
    for i, x in enumerate(ROWS):
        if not (mask >> i & 1):
            continue
        while x:
            t = x.bit_length()
            if t not in pivots:
                pivots[t] = x
                break
            x ^= pivots[t]
    return len(pivots)


R = [rank(x) for x in range(256)]


def maps(s):
    """For every draw, map every child position subset to its parent subset."""
    result = {}
    for d in DRAWS:
        ids = [chunk * (s // 2) + i for chunk in d for i in range(s // 2)]
        result[d] = [sum(1 << x for x in set(ids[i] for i in range(s)
                                               if M >> i & 1))
                     for M in range(1 << s)]
    return result


UP = maps(4)
DOWN = maps(2)


def local_check():
    """Non-singleton groups, genuine partial masks, and two distinct group starts."""
    b, q, s, J = 4, 2, 4, 2
    h = b // q
    M = 0b1001
    selected = {d: UP[d][M] for d in DRAWS}
    full = {d: UP[d][15] for d in DRAWS}

    def gain(K, B):
        return R[K | B] - R[K]

    # p[K] denotes N times the expected gain of a fresh child.
    tables = [{d: gain(K, selected[d]) for d in DRAWS} for K in range(256)]
    p = [sum(vals.values()) for vals in tables]
    for K, vals in enumerate(tables):
        assert J * (N * sum(t*t for t in vals.values()) - p[K]**2) <= N*N*s*s
        for d, e in product(DRAWS, repeat=2):
            if d[0] == e[0] or d[1] == e[1]:
                assert abs(vals[d] - vals[e]) <= s // J

    # Bucket by the FULL EXPOSED PREFIX of a group, not just by the rank.
    buckets = defaultdict(lambda: [0, 0, 0, 0])
    strict = observed = expected = error_h = 0
    for seed in product(DRAWS, repeat=b):
        K = 0
        prev = N * s
        drift = 0
        for start in range(0, b, h):
            base, B = K, 0
            rho, tau = [], []
            for d in seed[start:start+h]:
                assert prev >= p[K]
                prev = p[K]
                drift += p[base] - p[K]
                rho.append(tables[K][d])
                tau.append(tables[base][d])
                B |= selected[d]
                K |= full[d]
            delta = gain(base, B)
            assert all(x <= y for x, y in zip(rho, tau))
            assert sum(rho) <= delta <= sum(tau)
            strict += delta > sum(rho)
            observed += sum(tau) - sum(rho)
            cost_h = sum(abs(h*x-delta) for x in rho)
            noise_h = sum(abs(h*x-sum(tau)) for x in tau)
            assert cost_h <= noise_h + 2*h*(sum(tau)-sum(rho))
            error_h += cost_h
            bucket = buckets[seed[:start]]
            for i, term in enumerate((delta, sum(tau), h*p[base], 1)):
                bucket[i] += term
        assert drift <= N*h*s
        expected += drift
    for delta, tau, hpN, count in buckets.values():
        assert N*delta <= N*tau == hpN
        assert count >= N**h
    assert observed*N == expected
    assert strict > 0
    print("Local arrays", N**b, "strict group excesses", strict,
          "of", q*N**b, "conditional prefixes", len(buckets))
    print("Mean sum(tau-rho) = mean drift", F(observed, N**b),
          "mean local absolute error", F(error_h, h*N**b))


def lift(draw_maps, masks, h):
    """Return all parent masks. The array index, including duplicates, matters."""
    result = []
    for M in masks:
        prefix = 0
        for i in range(0, 2, h):
            base = union = prefix
            for dm in draw_maps[i:i+h]:
                union |= dm[M]
                prefix |= dm[-1]
            result.extend((base, union))
    return result


def estimate(parent, h):
    """Inverse of lift on estimates; integer units of 1/4 are enough here."""
    out = [[], []]
    for t in range(0, len(parent), 2):
        numerator = parent[t+1] - parent[t]
        assert numerator % h == 0
        group = (t//2) % (2//h)
        for i in range(group*h, (group+1)*h):
            out[i].append(numerator // h)
    return out


def hierarchy_check(h1, h2):
    """Every pair of arrays. The lower array is identical for both parents."""
    scale = 4
    seeds = tuple(product(DRAWS, repeat=2))
    suffix = []
    for a, b in seeds:
        children = [DOWN[a], DOWN[b]]
        suffix.append((lift(children, [3], h2), [d[-1] for d in children]))
    root_loss = duplicates = shortfall = total1 = total2 = total_local2 = 0
    loss2 = strict = 0
    for x, y in seeds:
        kids = [UP[x], UP[y]]
        Ks = [0, kids[0][-1]]
        # Rank tables refer to the full earlier siblings, not sampled leaves.
        ranks = [[R[K | z] - R[K] for z in child] for K, child in zip(Ks, kids)]
        rank1 = sum(r[-1] for r in ranks)
        assert rank1 == R[kids[0][-1] | kids[1][-1]] <= R[-1]
        root_loss += R[-1] - rank1
        conditional_loss = 0
        for M1, full in suffix:
            M0 = lift(kids, M1, h1)
            duplicates += len(set(M0)) < len(M0)
            # Correct root guesses are selected afresh for this seed.
            est1 = estimate([scale*R[z] for z in M0], h1)
            true1 = [[scale*r[z] for z in M1] for r in ranks]
            err1 = sum(abs(a-b) for aa, bb in zip(est1, true1)
                       for a, b in zip(aa, bb))
            actual, est, ideal = [], [], []
            prefix = 0
            for v, r in enumerate(ranks):
                actual.extend((r[full[0]], r[full[0] | full[1]] - r[full[0]]))
                est.extend(d[0] for d in estimate(est1[v], h2))
                ideal.extend(d[0] for d in estimate(true1[v], h2))
                for i in range(2):
                    K = Ks[v] | (kids[v][full[0]] if i else 0)
                    assert (prefix | K) == K
                    prefix |= kids[v][full[i]]
            assert sum(actual) <= R[prefix] <= R[-1]
            strict += sum(actual) < R[prefix]
            assert sum(actual) <= rank1
            conditional_loss += rank1 - sum(actual)
            err2 = sum(abs(scale*a-b) for a,b in zip(actual, est))
            local2 = sum(abs(scale*a-b) for a,b in zip(actual, ideal))
            inherited = sum(abs(a-b) for a,b in zip(ideal, est))
            assert inherited <= err1
            assert err2 <= inherited + local2
            total1 += err1
            total2 += err2
            total_local2 += local2
            counts = [min(2, max(0, x//scale)) for x in est]
            remove = max(0, sum(counts) - R[-1])
            for i, x in enumerate(counts):
                used = min(x, remove)
                counts[i] -= used
                remove -= used
            deficit = sum(max(0, a-b) for a,b in zip(actual, counts))
            assert scale*deficit <= err2 + scale*4
            shortfall += deficit
        assert 4**4 * conditional_loss <= 3**4 * len(seeds) * rank1
        loss2 += conditional_loss
    ns = len(seeds)**2
    assert 4**4 * root_loss <= 3**4 * len(seeds) * R[-1]
    assert strict > 0 and duplicates > 0
    if h1 == h2 == 1:
        assert total1 == total2 == shortfall == 0
    print("Two levels, group sizes", (h1,h2), "arrays", ns,
          "duplicate root masks", duplicates, "strict reference gaps", strict)
    print("E[err1, local2, err2]", [str(F(t, scale*ns))
          for t in (total1,total_local2,total2)], "E[rounding deficit]", F(shortfall, ns))
    print("E[rank loss stage 1, stage 2]", F(root_loss, len(seeds)), F(loss2, ns))


def conditioning_attack():
    # The first parent contains four distinguishable rows. Seeing all its child
    # lists therefore reveals the shared indices used by the second parent.
    first, second = UP[(0,1)], UP[(2,3)]
    K = first[-1]
    assert len(set(ROWS[:4])) == 4
    gains = [R[K | second[DOWN[d][-1]]] - R[K] for d in DRAWS]
    d, e = (3,3), (0,1)
    g1 = R[K | second[DOWN[d][-1]]] - R[K]
    K2 = K | second[DOWN[d][-1]]
    g2 = R[K2 | second[DOWN[e][-1]]] - R[K2]
    later = [R[K2 | second[DOWN[f][-1]]] - R[K2] for f in DRAWS]
    assert (g1,g2) == (0,2)
    assert gains == later
    assert F(sum(gains), N) == F(21,16)
    print("Exposing the other parent's whole array produces increasing conditional"
          " ranks", (g1,g2), "instead of prefix-only predictions", (F(21,16),)*2)


if __name__ == "__main__":
    conditioning_attack()
    local_check()
    for h1,h2 in ((2,2),(2,1),(1,2),(1,1)):
        hierarchy_check(h1,h2)
