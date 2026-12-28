"""Exact small cases for the two readings of scored sets in Section 2."""
from collections import Counter
from itertools import combinations, product
from math import comb


def subsets(A):
    return [frozenset(B) for i in range(len(A)+1) for B in combinations(sorted(A), i)]


def check(c, D):
    V = range(5)
    empty = frozenset()
    candidates = [s for s in subsets(V) if len(s) <= c]
    palette = list(product(range(c), repeat=len(V)))
    cliques = [s for s in subsets(V) if len(s) == c + 1]
    forbidden = set()
    good = set(palette)
    totals = [0, 0]

    def colorful(S, x):
        return len({x[v] for v in S}) == len(S)

    def verify(F, calc):
        for K in cliques:
            if not any(B <= K for B in forbidden):
                assert max(z for A, z in F.items() if A <= K) >= calc(K, None)
                totals[0] += 1
        for x in good:
            assert max(z for A, z in F.items() if colorful(A, x)) <= calc(None, x)
            totals[1] += 1
        for I in candidates:
            r = len(I)
            for i in range(r, c+1):
                assert sum(len(A) == i and I <= A for A in F) <= comb(c-r, i-r)*D**(i-r)
        return F, calc

    def edge(A):
        return verify({empty: 0, A: 1}, lambda K, x: int(A <= K if x is None else colorful(A, x)))

    def gate(left, right, f):
        L, u = left
        R, v = right
        pool = []
        for A, a in L.items():
            for B, b in R.items():
                if len(A | B) > c:
                    forbidden.add(A | B)
                else:
                    pool.append((A | B, f(a, b)))
        count = Counter()
        kept = {}
        selected = []
        for A, z in sorted(pool, key=lambda a: -a[1]):
            parts = subsets(A)
            while all(count[T] < D**(c-len(T)) for T in parts):
                count.update(parts)
                selected.append((A, z))
                for T in parts:
                    if count[T] == D**(c-len(T)):
                        kept[T] = z
            assert any(T in kept and kept[T] >= z for T in parts)
        assert empty in kept and len(selected) == D**c
        for T, z in kept.items():
            supporters = [A for A, a in selected if T <= A and z <= a]
            assert len(supporters) == D**(c-len(T))
            good.difference_update([x for x in good if colorful(T, x)
                                    and not any(colorful(A, x) for A in supporters)])
        return verify(kept, lambda K, x: f(u(K, x), v(K, x)))

    inputs = [edge(frozenset(e)) for e in combinations(V, 2)]
    node = inputs[0]
    for i, leaf in enumerate(inputs[1:]):
        node = gate(node, leaf, lambda a, b: 2*a + 3*b - 1)
        if i % 2:
            node = gate(node, inputs[i-1], max)
    assert forbidden and totals[0] > len(inputs) * len(cliques) and totals[1] > 10 * len(palette)
    print(c, D, len(forbidden), len(good), *totals)


print("colors capacity-base forbidden good-colorings clique-checks coloring-checks")
for colors in (2, 3):
    for base in (2, 3, 4):
        check(colors, base)
