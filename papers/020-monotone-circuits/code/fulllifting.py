"""Finite, exact stress tests for the lifting audit. No asymptotic claim follows from these tests."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from random import Random


def subsets(a):
    s = a
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & a


def sign_alignment():
    n = 3
    full = (1 << n) - 1
    members = tuple(range(1, full + 1))
    # Encode the colorings that witness each prescribed word as a bit set.
    demands = {a: [0] + [sum(1 << x for x in range(full + 1) if x & a == w)
                           for w in subsets(a)] for a in members}
    trials, strict = 0, 0
    for choices in product(*(demands[a] for a in members)):
        for mask in range(full + 1):
            witnesses, aligned = 0, 0
            for a, demand in zip(members, choices):
                if demand and a & mask == a:
                    witnesses |= demand
                    aligned |= demands[a][1]
            assert witnesses.bit_count() >= aligned.bit_count()
            strict += witnesses.bit_count() > aligned.bit_count()
            trials += 1
    print('Sign alignment on all three-cell families, prescriptions and masks:', trials, 'strict:', strict)


def min_cut_deletion():
    # Enumerate cuts by subsets B of right vertices. The cheapest such cut
    # places every left vertex having all its neighbors in B on the source side.
    n, full = 3, 7
    words = range(1 << n)
    label = {(a, w): sum(1 << x for x in words if x & a == w)
             for a in words for w in subsets(a)}
    shattered = {s: [all(label[a, w] & s for w in subsets(a)) for a in words]
                 for s in range(1 << (1 << n))}
    failed, cases, nonempty = 0, 0, 0
    for num, den in [(1, 3), (1, 2), (4, 5)]:
        def mass(a, nfree):
            # Integer weight in common denominator (2 den)^nfree
            return num ** (a.bit_count()) * (2 * (den - num)) ** (nfree-a.bit_count())
        blocked = {}
        for e in words:
            for w in subsets(e):
                for outside in subsets(label[e, w]):
                    # outside is the subset of right vertices NOT on the source side
                    blocked[e, w, outside] = sum(mass(a, n - e.bit_count())
                        for a in subsets(full ^ e) for sigma in subsets(a) if not label[a, sigma] & outside)
        cmass = {a: 2 ** a.bit_count() * mass(a, n) for a in words}
        for support in range(1, 1 << (1 << n)):
            weights = {x: 1 + ((x * x + 7 * support + 3 * x * support) % 17) for x in words}
            weight = {a: sum(weights[x] for x in words if a & (1 << x)) for a in subsets(support)}
            Z = weight[support]
            for scale in [lambda j: 3 ** (6 * (j + 1)), lambda j: 3 ** (j + 1), lambda j: 2]:
                lost = 0
                failures = set()
                for e in words:
                    total = (2 * den) ** (n - e.bit_count())
                    factor = scale(e.bit_count())
                    for w in subsets(e):
                        eligible = support & label[e, w]
                        cases += 1
                        for b in subsets(eligible):
                            blocked_mass = blocked[e, w, eligible ^ b]
                            if 2 * (total - blocked_mass) * Z + factor * weight[b] * total < total * Z:
                                assert 2 * blocked_mass > total and factor * weight[b] < Z
                                # Compute the actual neighborhood, which may be smaller than B.
                                neighbors = 0
                                for a in subsets(full ^ e):
                                    for sigma in subsets(a):
                                        nb = eligible & label[a, sigma]
                                        if not nb & (eligible ^ b):
                                            neighbors |= nb
                                assert neighbors & b == neighbors
                                lost |= neighbors
                                failures.add(e)
                                nonempty += bool(neighbors)
                                failed += 1
                                break
                remainder = support ^ lost
                for u in words:
                    if any(e & u == e for e in failures):
                        ok = sum(cmass[c] for c in words if shattered[remainder][u | c])
                        assert 2 * ok < (2 * den) ** n
    print('Min-cut and simultaneous deletion, three-cell cases:', cases, 'failed flows:', failed,
          'with nonempty deleted neighborhood:', nonempty)


def two_tags():
    # Use small R and a density of 1/2 per round to stress tag domination.
    # Only the algebraic invariants, not the asymptotic loss bounds, apply here.
    rng = Random(2)
    n = 4
    all_sets = range(1 << n)
    trials, pointwise_violations = 0, 0
    for _ in range(7):
        masses = {a: rng.randint(1, 9) for a in rng.sample(list(all_sets), 7)}
        pi = {a: Q(w, sum(masses.values())) for a, w in masses.items()}
        total_second = defaultdict(Q)
        by_union = defaultdict(lambda: defaultdict(Q))
        count_union = defaultdict(int)
        for b1, b2 in product(all_sets, repeat=2):
            law = {(a, a, a): w for a, w in pi.items()}
            union = 0
            for b, maxsize in [(b1, 2), (b2, 1)]:
                union |= b
                posterior = defaultdict(Q)
                for (_, d, y), w in law.items():
                    posterior[d, y] += w * (1 << d.bit_count())
                new = defaultdict(Q)
                for (x, d, _), w in law.items():
                    feasible = [(e, y, v) for (e, y), v in posterior.items() if not e & ~(b | d)]
                    z = sum(v for e, y, v in feasible)
                    for e, y, v in feasible:
                        f = d & e
                        if f.bit_count() <= maxsize:
                            new[x, f, y] += w * v / z
                law = new
                for (x, f, y) in law:
                    assert f & ~x == 0 and y & ~(union | f) == 0
                for x in pi:
                    assert sum(w for (a, _, _), w in law.items() if a == x) <= pi[x]
            count_union[union] += 1
            for (x, f, y), w in law.items():
                assert (y & ~union) & ~x == 0
                total_second[y] += w / (1 << (2*n))
                by_union[union][y] += w
            trials += 1
        assert all(total_second[y] <= pi[y] for y in pi)
        pointwise_violations += sum(any(by_union[u][y] > count_union[u] * pi[y] for y in pi)
                                    for u in all_sets)
    print('Two posterior rounds on four cells, histories:', trials,
          'conditional second-tag domination fails on this many (law, union) pairs:', pointwise_violations)


def exponents():
    trials = 0
    for d, a in product([1, 2, 100, Q(3, 2)], [Q(1, 9), Q(1, 32), Q(1, 1000)]):
        K = int(8*(d+3)/a)+1
        omega = a/(100*K)
        u = int(16*(d+2)/omega)+3
        k = 2*u+1
        slope = omega/(2*k)
        power = 2*u*u + 6*u + 1
        sigma = Q(1, 8*u)
        kappa = Q(1, 8)
        dp = u - Q(1, 2)
        delta = min(omega/4, slope/(128*(u+1)**2), Q(d+1, 8*(u+2)), omega/(8*k*power))/2
        xi = delta/(8*u)
        assert (dp+kappa)/(1-sigma) < u
        assert 4*delta < slope
        assert kappa*(slope-2*delta) > 4*delta
        assert min(sigma*(slope-2*delta), d+1) > (2*(u-1)+4)*delta
        assert (u-dp-kappa)*(slope-2*delta) > (2*u+4)*delta
        assert d+1-omega*dp/4+k*power*delta < 0 and -omega/2+k*power*delta < 0
        assert xi*u < delta/4 and delta/2 < a/16
        assert 3*a/4-3*K*omega > 5*a/8
        assert a/3 < a-3*K*omega and a/2 < a-3*K*omega
        assert a/3-a/2+xi < 0
        assert d+1-(K-1)*a/4 < a/2
        trials += 1
    print('Representative exact-rational parameter schedules:', trials)


if __name__ == '__main__':
    sign_alignment()
    min_cut_deletion()
    two_tags()
    exponents()
