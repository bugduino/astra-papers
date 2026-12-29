"""Exact, small illustrations of the constructions in Study 021 (Python 3.10+)."""
from fractions import Fraction
from itertools import combinations, product
from math import comb


def parity(x):
    return x.bit_count() & 1


def binary_rank(rows):
    basis = {}
    for value in rows:
        while value:
            pivot = value.bit_length()
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]
    return len(basis)


def rational_rank(rows):
    basis = {}
    for entries in rows:
        row = list(map(Fraction, entries))
        for i, x in enumerate(row):
            if not x:
                continue
            if i not in basis:
                basis[i] = [y / x for y in row]
                break
            row = [y - x * z for y, z in zip(row, basis[i])]
    return len(basis)


def fano():
    pts = range(1, 8)
    bases = [set(r) for r in combinations(pts, 3) if binary_rank(r) == 3]
    assert len(bases) == 28
    table = [[sum(parity(v & y) for v in r) for y in pts] for r in bases]
    for r, count in [({4, 2, 1}, 2), ({6, 1, 4}, 1)]:
        assert table[bases.index(r)][0b110 - 1] == count
    assert min(map(min, table)) == 1
    assert rational_rank(table) == 7
    for u, v in product(pts, repeat=2):
        numerator = sum(parity(u & y) * (-2) * (-1) ** parity(v & y) for y in pts)
        assert numerator == 8 * (u == v)
    for mask in range(128):
        s = {i for i in pts if mask & (1 << (i - 1))}
        spans = binary_rank(s) == 3
        assert spans == any(r <= s for r in bases)
        assert spans == all(any(parity(y & v) for v in s) for y in pts)
    print("Fano plane: 28 bases, 7 columns, rank 7, minimum 1. All 128 subsets checked.")


def binary_example():
    n, b = 4, 2
    m = n * b
    tests = [3, 5, 9, 6, 10, 12, 7, 14]
    blocks = [3 << (b * j) for j in range(n)]
    masks = [sum(block for j, block in enumerate(blocks) if s >> j & 1) for s in tests]
    words = range(1 << m)
    hyperplanes = {y: {v for v in words if v and not parity(v & y)} for y in words if y}
    assert all(binary_rank(h) == m - 1 for h in hyperplanes.values())
    good = 0
    checks = 0
    for x in words:
        rows = [(1 << i) ^ (x & mask) for i, mask in enumerate(masks)]
        if binary_rank(rows) != m:
            continue
        good += 1
        assert 0 not in rows and len(set(rows)) == m
        outputs = set()
        for y in words:
            z = sum(parity(x & y & block) << j for j, block in enumerate(blocks))
            out = y ^ sum(parity(z & s) << i for i, s in enumerate(tests))
            outputs.add(out)
            if y:
                assert out.bit_count() == len(set(rows) - hyperplanes[y]) >= 1
                checks += 1
        assert len(outputs) == len(words)
    assert good >= len(words) // (1 << n)
    print(f"Four blocks: {good}/{len(words)} invertible labels. {checks} table entries checked.")


def cube():
    k = 2
    vertices = range(1 << k)
    edges = [(v, v ^ (1 << j)) for v in vertices for j in range(k)]
    incident = [sum(1 << i for i, e in enumerate(edges) if v in e) for v in vertices]
    assert all(mask.bit_count() == 2 * k for mask in incident)
    for t in range(1 << len(vertices)):
        size = t.bit_count()
        cut = sum(((t >> a) ^ (t >> b)) & 1 for a, b in edges)
        assert len(vertices) * cut >= 4 * size * (len(vertices) - size)
    words = range(1 << len(edges))
    terms = {}
    for v, mask in enumerate(incident):
        local = [x for x in words if x & mask == x]
        for x, y in product(local, repeat=2):
            if parity(x & y) != (v == 0):
                terms[v, x, y] = len(terms)
    assert len(terms) == 496
    counts = {1: 0, 3: 0}
    for x, y in product(words, repeat=2):
        hits = 0
        for v, mask in enumerate(incident):
            key = (v, x & mask, y & mask)
            if key in terms:
                # The two copies split one matched term for either value of its own bit.
                for bit in (0, 1):
                    assert sum(bit == b for b in (0, 1)) == 1
                hits += 1
        failed = sum(parity(x & y & mask) != (v == 0) for v, mask in enumerate(incident))
        assert hits == failed and hits in (1, 3)
        counts[hits] += 1
    print(f"Directed square: {len(terms)} raw terms, {2*len(terms)} split terms.")
    print(f"Counts on {len(words)**2} assignments: {counts[1]} with one, {counts[3]} with three.")


def scales():
    # Compare exponents or exact integer counts. Never materialize the huge matrices.
    for k in (128, 129, 256, 512):
        q = 1 << k
        n, b, d = q*q, 1024*k*q, q//128
        m = n*b
        ell_log = 8*k*q
        assert n <= 2*d*ell_log and 128*d <= n
        assert b == 128*ell_log and 8*d*ell_log == k*q*q//2
        assert (1+m).bit_length()*q <= 2*ell_log
        assert 1 + 4*d*(1+m).bit_length() <= 16*ell_log
        assert 2*(1 << 61)*k < q**4
        assert 17*(2*k+b) <= 20000*k*q <= k*q*q//4
        assert 8*d + 260*d + 4 + 2 <= 8192*d
        assert 4 + 1 - 8192*d < -768*d
    for n, b in ((4, 2), (18, 1)):
        mask = (1 << b) - 1
        count = sum(sum(bool((x >> (j*b)) & mask) for j in range(n)) <= 17
                    for x in range(1, 1 << (n*b)))
        assert count == sum(comb(n, j)*mask**j for j in range(1, min(17, n)+1))
    print("Parameter checks for k = 128, 129, 256, 512 and two exact ground-set counts passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are enabled.")
    fano()
    binary_example()
    cube()
    scales()
