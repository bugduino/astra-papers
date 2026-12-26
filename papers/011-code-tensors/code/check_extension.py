"""Finite checks for Sections 4 and 5. Run with Python 3."""
from collections import Counter, defaultdict
from itertools import product
from random import Random


def check_width():
    """Bound each distance by 1/2 + 2xy + 4xyz, then sum, using integers."""
    count = 0
    for d in range(4, 65, 2):
        for i, j in product(range(d // 2 + 1), repeat=2):
            k = d - i - j
            if k > d // 2:
                continue
            # Proportions i/d, j/d, k/d. Scale lengths by 2 d^3.
            perimeter = 0
            for x, y, z in ((i, j, k), (j, k, i), (k, i, j)):
                distance_squared = 4 * d**4 * ((x + y) * d - (x - y)**2)
                upper = d**3 + 4 * x * y * d + 8 * x * y * z
                assert 0 <= distance_squared <= upper**2
                perimeter += upper
            assert perimeter <= 16 * d * (i * j + j * k + k * i)
            count += 1
    return count


def check_lifts():
    """Count original oriented cuts giving each proper moving cut."""
    cases = 0
    for d, j in product(range(4, 11, 2), range(6)):
        full = (1 << d) - 1
        counts = Counter(s & full for s in range(1, (1 << (d + j)) - 1))
        assert all(counts[u] == 2**j for u in range(1, full))
        assert counts[0] == counts[full] == 2**j - 1
        cases += 1
    return cases


def expand(left, right):
    """Ordinary polynomial multiplication, keeping all powers."""
    result = defaultdict(complex)
    for a, x in left.items():
        for b, y in right.items():
            result[tuple(u + v for u, v in zip(a, b))] += x * y
    return result


def disjoint(left, right):
    """Coefficients after reduction modulo each squared variable."""
    result = [0j] * len(left)
    count = 0
    for union in range(len(result)):
        a = union
        while True:
            result[union] += left[a] * right[union ^ a]
            count += 1
            if a == 0:
                break
            a = (a - 1) & union
    assert count == 3 ** (len(left).bit_length() - 1)
    return result


def check_circuit(j, rng):
    # Evaluate the moving variables first. The constant term can be nonzero.
    # All real and imaginary parts are small integers, exact in binary64.
    def affine():
        poly = {(0,) * j: rng.randint(-2, 2)}
        masked = [0j] * (1 << j)
        masked[0] = poly[(0,) * j]
        for i in range(j):
            value = sum(rng.randint(-2, 2) * w for w in (1, 1j, -1))
            poly[tuple(int(k == i) for k in range(j))] = masked[1 << i] = value
        return poly, masked

    def gate(a, b):
        poly = expand(a[0], b[0])
        masked = disjoint(a[1], b[1])
        for mask, value in enumerate(masked):
            exponents = tuple((mask >> k) & 1 for k in range(j))
            assert poly.get(exponents, 0) == value
        return poly, masked

    a, b, c = affine(), affine(), affine()
    shared = gate(a, b)
    left = gate(shared, c)
    right = gate(shared, a)
    gate(left, right)
    gate(left, left)


def check_selector():
    # A two-site example in which an independent index at each site fails.
    # Each tuple specifies a pair of local tables with a two-letter joining wire.
    tables = [((2, 1), (3, -1)), ((-1, 2), (3, -1)), ((0, 1), (0, 1))]
    def dot(l, r):
        return sum(a * b for a, b in zip(l, r))
    joint = sum(dot(l, r) for l, r in tables)
    independent = sum(dot(l, r) for l, _ in tables for _, r in tables)
    assert joint == 1 and independent != joint


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_selector()
    print(f"Common selector and {check_width()} ordered three-part width estimates checked.")
    rng = Random(11)
    for size in range(6):
        for _ in range(10):
            check_circuit(size, rng)
    print(f"Shared-gate contraction checked on 60 circuits and cut lifts on {check_lifts()} layouts.")
