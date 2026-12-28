"""Finite exact checks for the matching proof, ordered tags and column preparation.

The small rates here are for algebraic checks, not the asymptotic parameter range.
Run with python3 match_groups.py from the project directory.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product


def subsets(a):
    s = a
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & a


def bernoulli(n, p):
    return [p ** i.bit_count() * (1 - p) ** (n - i.bit_count())
            for i in range(1 << n)]


def marginal(law, i):
    out = defaultdict(Q)
    for terms, w in law.items():
        out[terms[i]] += w
    return out


def check_ordered():
    # Four disjoint optional edges and an implicit common edge. Unequal row
    # weights and cardinalities. Two sustained rounds and a final enlargement.
    scores = {0: 6, 1: 0, 2: 3, 5: 1, 10: 1, 12: 2, 14: 4, 15: 5}
    weights = {0: 1, 1: 4, 2: 2, 5: 1, 10: 3, 12: 3, 14: 1, 15: 2}
    pi = {i: Q(w, sum(weights.values())) for i, w in weights.items()}
    m, ell, rate, extra = 4, 1, Q(1, 3), Q(1, 5)
    limit = Q(1, 2 ** ell)
    pb, pe = bernoulli(m, rate), bernoulli(m, extra)
    full = (1 << m) - 1
    lost = defaultdict(Q)
    history_count = 0

    def step(mu, old_union, j, prior):
        nonlocal history_count
        history_count += 1
        old_second = marginal(mu, 2)
        old_first = marginal(mu, 0)
        averaged_unordered = defaultdict(Q)
        averaged_ordered = defaultdict(Q)
        posteriors = {}
        order_loss = Q()
        children = []
        for b, bp in enumerate(pb):
            nu = defaultdict(Q)
            for (x, d, tag), w in mu.items():
                u = b | d
                if u not in posteriors:
                    pool = [(d1, t1, w1 / rate ** d1.bit_count())
                            for (_, d1, t1), w1 in mu.items() if not d1 & ~u]
                    z = sum(v for _, _, v in pool)
                    posteriors[u] = [(d1, t1, v/z) for d1, t1, v in pool]
                posterior = posteriors[u]
                for _, t1, v in posterior:
                    averaged_unordered[t1] += bp * w * v
                ok = [(d1, t1, v) for d1, t1, v in posterior
                      if scores[t1] <= scores[tag]]
                good = sum(v for _, _, v in ok)
                if good < limit:
                    order_loss += bp * w
                    continue
                for d1, t1, v in ok:
                    cut = d & d1
                    mass = w * v/good
                    if 2 * cut.bit_count() > j:
                        lost['intersection'] += prior * bp * mass
                        continue
                    assert not cut & ~x
                    assert not t1 & ~(old_union | b | cut)
                    assert scores[t1] <= scores[x]
                    averaged_ordered[t1] += bp * mass
                    nu[x, cut, t1] += mass
            for x, v in marginal(nu, 0).items():
                assert v <= old_first[x]
            children.append((nu, b, bp))
        assert dict(averaged_unordered) == dict(old_second)
        assert order_loss <= limit * sum(mu.values())
        for tag, mass in averaged_ordered.items():
            assert mass * limit <= old_second[tag]
        lost['order'] += prior * order_loss
        return children

    mu0 = {(x, x, x): v for x, v in pi.items()}
    raw = [defaultdict(Q) for _ in range(1 << m)]
    for mu1, b1, p1 in step(mu0, 0, m, Q(1)):
        for mu2, b2, p2 in step(mu1, b1, m//2, p1):
            u = b1 | b2
            # Aggregate the independent enlargement bits on the base union.
            for e in subsets(full ^ u):
                w = u | e
                pw = p1 * p2 * pe[e] / (1 - extra) ** u.bit_count()
                for (x, d, tag), v in mu2.items():
                    f = tag & ~w
                    assert not f & ~d and not f & ~x and f.bit_count() <= ell
                    raw[w][x, f, tag] += pw * v
    pw = bernoulli(m, 1 - (1 - rate)**2 * (1 - extra))
    second = defaultdict(Q)
    independent_x_bad = Q()
    retained = Q()
    for w, unnorm in enumerate(raw):
        rho = {a: v/pw[w] for a, v in unnorm.items()}
        for x, v in marginal(rho, 0).items():
            assert v <= pi[x]
        for tag, v in marginal(unnorm, 2).items():
            second[tag] += v
        all_f = set(marginal(rho, 1))
        cutoff = Q(1, m ** (4 * ell))
        for x in pi:
            heavy = any(
                not f & ~x and sum(v for (_, fr, tag), v in rho.items()
                                   if fr == f and scores[tag] <= scores[x]) >= cutoff
                for f in all_f)
            if not heavy:
                independent_x_bad += pw[w] * pi[x]
    retained = sum(second.values())
    assert retained + sum(lost.values()) == 1
    assert independent_x_bad <= sum(lost.values()) + Q(1, m**(2*ell))
    assert all(v <= 2**(2*ell) * pi[t] for t, v in second.items())
    assert all(x > 0 for x in lost.values()) and len(lost) == 2
    print('Ordered posterior histories:', history_count,
          '| final masks:', len(pw),
          '| retained mass:', round(float(retained), 6),
          '| maximum second-tag inflation:', round(float(max(second[t]/pi[t] for t in pi)), 6))
    # A conditional second-tag bound given the first tag would be false,
    # even with the legal no-round rule. The proof never uses such a bound.
    m0, l0, tiny = 2, 2, Q(1, 10**9)
    assert 1 > m0 ** (3*l0) * tiny


def check_columns(b, n, z, couple):
    # Work off the already fixed endpoints of C. Every possible surviving
    # subset of words can occur here before maximizing the additional pattern.
    words = list(product(range(b), repeat=n))
    full = (1 << len(words)) - 1
    patterns = []
    for pattern in product(range(-1, b), repeat=n):
        coords = sum((x >= 0) << i for i, x in enumerate(pattern))
        cell = sum(1 << j for j, word in enumerate(words)
                   if all(a < 0 or a == v for a, v in zip(pattern, word)))
        d = coords.bit_count()
        weight = z.denominator**d * z.numerator**(n-d)
        patterns.append((coords, cell, weight))
    eligible, median_tests, impossible, positive_errors = 0, 0, 0, 0
    if couple:
        # Zeros designate the special label. The product union of two
        # independent 1/8-samples has inclusion probability 15/64.
        p = Q(1, 8)
        labels = [sum((x == 0) << i for i, x in enumerate(word)) for word in words]
        q1 = bernoulli(n, p)
        union = bernoulli(n, 1 - (1 - p)**2)
        upper = []
        for fam in range(1 << (1 << n)):
            if all(not ((fam >> i) & 1) or all((fam >> (i | j)) & 1
                   for j in range(1 << n)) for i in range(1 << n)):
                upper.append((sum(v for j, v in enumerate(union) if (fam >> j) & 1),
                              sum(1 << j for j, v in enumerate(labels) if (fam >> v) & 1)))
        # Every upward cut generates the same exact coupling deficit as
        # the finite transportation problem (Hall's criterion).
        table = {}
        for s in range(1, full + 1):
            covers = [any((s >> i) & 1 and not mask & ~a for i, a in enumerate(labels))
                      for mask in range(1 << n)]
            vals = [sum(v for j, v in enumerate(q1) if covers[i | j])
                    for i in range(1 << n)]
            prob = sum(v for j, v in enumerate(union) if covers[j])
            assert prob == sum(v*u for v, u in zip(vals, q1))
            table[s] = prob, min(vals), max(vals)
    for a in range(1, full + 1):
        mass = a.bit_count()
        best = max(patterns, key=lambda x: (a & x[1]).bit_count() * x[2])
        fixed, mask, weight = best
        group = a & mask
        count = group.bit_count()
        length = fixed.bit_count()
        assert count > 0
        assert mass * (b * z.numerator)**length <= b**n * z.denominator**length
        for coords, cell, w in patterns:
            if not coords & fixed:
                assert (group & cell).bit_count() * w <= count * z.numerator**n
        if not couple or count != mass or length:
            continue
        eligible += 1
        deficit = max(pu - Q((mask & a).bit_count(), mass) for pu, mask in upper)
        positive_errors += int(deficit > 0)
        for s in subsets(a):
            if 2 * s.bit_count() < mass:
                continue
            median_tests += 1
            prob, lo, hi = table[s]
            assert prob >= Q(s.bit_count(), mass) - deficit
            assert hi >= prob
            impossible += int(lo == 0)
    print(f'Column alphabet {b}, free length {n}: {full} subsets checked.', end='')
    if couple:
        print(f' {eligible} original capped sources, {positive_errors} with positive deficit,'
              f' {median_tests} half-mass restrictions, {impossible} with some impossible first sample.')
        assert eligible > 0 and positive_errors > 0 and impossible > 0
    else:
        print()


if __name__ == '__main__':
    check_ordered()
    check_columns(2, 4, Q(2, 3), False)
    check_columns(2, 3, Q(2, 3), True)
    check_columns(3, 2, Q(9, 20), True)
