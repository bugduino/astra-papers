"""Independent finite tests. Run with python3 -B code/verify.py."""
from itertools import combinations_with_replacement, permutations, product
from math import factorial, prod
from random import Random

from reduction import build, conjunction, literal, normalize, triple


def gap(rows, sign):
    variables = sorted({abs(x) for row in rows for x in row})
    for bits in product(range(2), repeat=len(variables)):
        a = dict(zip(variables, bits))
        if all(sum(a[abs(x)] ^ (x < 0) for x in row) == 1 for row in rows):
            yield (-1) ** a[sign]


def structure(order):
    """Treat the output simply as a bipartite graph."""
    for side in (None, 0, 1):
        nbrs = order.lower(side)
        u = order.n_upper
        adj = [set() for _ in range(u + len(nbrs))]
        for j, row in enumerate(nbrs, u):
            assert 1 <= len(set(row)) == len(row) <= 4
            for i in row:
                assert 0 <= i < u
                adj[i].add(j)
                adj[j].add(i)
        assert max(map(len, adj)) <= 82
        seen, todo = {0}, [0]
        while todo:
            for v in adj[todo.pop()] - seen:
                todo.append(v)
                seen.add(v)
        assert len(seen) == len(adj)
    assert order.lower(1)[:-1] == order.lower(0)[:-1] == order.lower()
    assert order.endpoints[0] != order.endpoints[1]


def extensions(n, rows, before=None):
    """Count permutations without using link, clause or orientation identities.

    For a subset S of the upper level retain all lower neighbors of S.
    If v is the last upper vertex, deleting v can free some lower vertices.
    Insert those distinct elements anywhere among the remaining elements.
    """
    masks = [0] * n
    for j, row in enumerate(rows):
        for v in row:
            masks[v] |= 1 << j
    size = n + len(rows)
    table = [factorial(i) for i in range(size + 1)]
    inject = [[table[j] // table[i] for i in range(j+1)] for j in range(size)]
    count, hit, size_s = [0] * (1 << n), [0] * (1 << n), [0] * (1 << n)
    count[0] = 1
    if before:
        a, b = (1 << i for i in before)
    for s in range(1, 1 << n):
        first = s & -s
        hit[s] = hit[s ^ first] | masks[first.bit_length() - 1]
        size_s[s] = s.bit_count() + hit[s].bit_count()
        if before and s & b and not s & a:
            continue
        row = inject[size_s[s] - 1]
        t, value = s, 0
        while t:
            bit = t & -t
            prev = s ^ bit
            value += count[prev] * row[size_s[prev]]
            t ^= bit
        count[s] = value
    assert size_s[-1] == size
    return count[-1]


def check_dp():
    # Compare the counter against permutation enumeration on all 3 x 2
    # incidence matrices without an isolated lower vertex.
    choices = [tuple(i for i in range(3) if j >> i & 1) for j in range(1, 8)]
    for rows in product(choices, repeat=2):
        perms = [p for p in permutations(range(5))
                 if all(p[3+j] < p[v] for j, row in enumerate(rows) for v in row)]
        assert extensions(3, rows) == len(perms)
        assert extensions(3, rows, (0, 1)) == sum(p[0] < p[1] for p in perms)
    print("Counter vs permutations on 49 small graphs: passed")
    results = []
    for pin in (-1, 1):
        graph = build([(pin,)], 1)
        structure(graph)
        n, pair = graph.n_upper, graph.endpoints
        e0, e1 = (extensions(n, graph.lower(i)) for i in (0, 1))
        f, b = (extensions(n, graph.lower(), p) for p in (pair, pair[::-1]))
        assert (e1 - e0) * pin < 0 and (f - b) * pin < 0
        print("Pin", pin, "upper", n, "lower before leaf", len(graph.lower()))
        print("  e(Q1) - e(Q0) =", e1-e0)
        print("  forward - reverse =", f-b)
        results.append((e0, e1, f, b))
    x, y, f, b = results[0]
    assert results[1] == (y, x, b, f)


def value(rows, levels):
    return prod(min(levels[i] for i in row) for row in rows)


def check_local():
    levels = range(1, 7)
    pairs = list(combinations_with_replacement(levels, 2))
    n = 0
    for a, b, c in product(pairs, repeat=3):
        lo, hi = max(a[0], b[0], c[0]), min(a[1], b[1], c[1])
        vs = a + b + c
        even, odd = [triple((0, 1), (2, 3), (4, 5), p) for p in (0, 1)]
        h0, h1 = value(even, vs), value(odd, vs)
        assert h1 >= h0 and (h1 > h0) == (lo < hi)
        for z in levels:
            lv = vs + (z,)
            e, o = (value([row + (6,) for row in rows], lv) for rows in (even, odd))
            assert o >= e and (o > e) == (lo < min(hi, z))
            assert h1 * e >= h0 * o and (h1 * e > h0 * o) == (max(lo, z) < hi)
            n += 1
    print("Link tests including ties:", n)
    n = 0
    # Positive literal reads T1. Give T1 the test value t.
    rows = literal((0, 1), (3, 2), True, 4, 5)
    for a, b, t, u, r, q in product(levels, repeat=6):
        x = value(rows, (a, b, t, u, r, q))
        y = value(rows, (b, a, t, u, r, q))
        if r >= q:
            assert x == y
        elif a < r and min(t, u) < r and q < min(b, max(t, u)):
            base = a * prod(min(a, v) * min(r, v) for v in (t, u))
            assert x == base*q and y == base*(r if t < u else q)
        else:
            continue
        n += 1
    print("Literal table and reversed cuts:", n)


def signed_sums(graph, levels):
    """Sum raw products over all pair orientations at fixed sorted levels.

    Keep both values of the last orientation, using a two-state transfer
    calculation for the path. Do not use any signed-link simplification.
    """
    def flip(p):
        a, b = p
        levels[a], levels[b] = levels[b], levels[a]

    extra = list(graph.variables.values()) + [p for p, _ in graph.clauses]
    rows = [row for _, block in graph.clauses for row in block]
    x, y = graph.endpoints
    assert levels[x] < levels[y]
    total = 0
    for bits in product(range(2), repeat=len(extra)):
        for p, bit in zip(extra, bits):
            if bit:
                flip(p)
        a, b = graph.path[0]
        weights = [levels[b], levels[a]]
        for left, right, block in zip(graph.path, graph.path[1:], graph.links):
            new = [0, 0]
            for i, wi in enumerate(weights):
                for j in (0, 1):
                    new[j] += wi * value(block, levels)
                    flip(right)
                flip(left)
            weights = new
        total += (weights[0]-weights[1]) * value(rows, levels)
        for p, bit in zip(extra, bits):
            if bit:
                flip(p)
    return total * (levels[y]-levels[x]), total


def check_signs():
    # The following list systems have the same incidences within each row
    # of 'cases'. One system per row has a unique positive assignment.
    cases = [
        [[(-1,)], [(1,)]],
        [[(1, 2), (-2,)], [(1, 2), (2,)], [(-1, 2), (2,)]],
        [[(2, 1), (-2,), (1,)], [(2, 1), (-2,), (-1,)]],
        [[(2, 1, 3), (2,)], [(2, 1, 3), (-2,)]],
        [[(2, 1, 3), (1,)], [(2, 1, 3), (-1,)], [(2, -1, 3), (1,)]],
    ]
    rng = Random(107)
    seen = set()
    trials = 0
    for systems in cases:
        for mode in range(4):
            ref = None
            for rows in systems:
                graph = build(rows, 1)
                structure(graph)
                g = sum(gap(rows, 1))
                if ref is None:
                    levels = [None] * graph.n_upper
                    pairs = graph.path + list(graph.variables.values()) + [
                        p for p, _ in graph.clauses]
                    for i, j in pairs:
                        levels[i] = rng.randrange(1, 5)
                        levels[j] = rng.randrange(10, 15)
                    for i, j in graph.cuts:
                        levels[i] = rng.randrange(5, 7)
                        levels[j] = rng.randrange(7, 10)
                    r, q = graph.cuts[0]
                    if mode == 1:
                        levels[r], levels[q] = levels[q], levels[r]
                    if mode == 2:
                        levels[r] = levels[q]
                    if mode == 3:
                        levels[graph.path[0][0]] = levels[r]
                raw = signed_sums(graph, levels.copy())
                if ref is None:
                    assert abs(g) == 1
                    ref = tuple(g*t for t in raw)
                    assert all(t > 0 if mode == 0 else t == 0 for t in ref)
                assert raw == tuple(t*g for t in ref)
                seen.add(g)
                trials += 1
    print("Path and clause sums:", trials, "signed counts", sorted(seen))


def check_encoding():
    gate = conjunction(1, 2, 3, 4)
    for a, b, z in product((False, True), repeat=3):
        rows = gate + [(i if bit else -i,) for i, bit in enumerate((a, b, z), 1)]
        assert list(gap(rows, 1)) == ([(-1)**a] if (a and b) == z else [])
    for mask in product((-1, 1), repeat=4):
        row = tuple(i*t for i, t in enumerate(mask, 1))
        rows = [row, (1, -2)]
        normalized, sign = normalize(rows, 1)
        assert sorted(gap(rows, 1)) == sorted(gap(normalized, sign))
    for rows in (gate + [(3,)], [(1, -1)], [(1,), (-1,)], [(1, 1, -2)]):
        normalized, sign = normalize(rows, 1)
        structure(build(normalized, sign))
    print("AND gate, splitting, copies and graph structure: passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so validation checks are active.")
    check_encoding()
    check_local()
    check_signs()
    check_dp()
