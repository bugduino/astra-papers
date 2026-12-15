"""Finite checks for the folded-cube paper. Requires Python 3.10+.

Integers are binary vectors. The bit numbered v refers to vertex v.
All checks run even when Python's -O flag is enabled.
"""

from math import comb


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def verify(k: int) -> tuple[int, ...]:
    n = 4**k
    mask = n - 1
    generators = {1 << i for i in range(2 * k)} | {mask}

    def transform(x: int) -> int:
        return x ^ (mask if x.bit_count() % 2 else 0)

    # Linearity and translation invariance reduce all pairs to differences.
    for x in range(n):
        require(transform(transform(x)) == x, f"involution failed at {k=}, {x=}")
        near = 2 * k - x.bit_count() <= 1
        require((transform(x) in generators) == near, f"edge mismatch at {k=}, {x=}")

    # Row v of I+A selects v and all its neighbors. Reduce the rows over
    # F_2, broadcasting one parity for each vector in the resulting basis.
    checks = [
        sum(1 << (v ^ step) for step in generators | {0}) for v in range(n)
    ]
    basis: dict[int, int] = {}
    for row in checks:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]

    # Reconstruct each receiver's coefficient vector. This checks decoding
    # simultaneously on all binary inputs, without enumerating 2**n messages.
    for v, residual in enumerate(checks):
        decoded = sum(1 << (v ^ step) for step in generators)
        while residual:
            parity = basis[residual.bit_length() - 1]
            residual ^= parity
            decoded ^= parity
        require(decoded == 1 << v, f"decoding failed at {k=}, {v=}")

    rank = len(basis)
    storage = n - rank
    require(2 * storage == n + 2**k, f"rank formula failed at {k=}")
    s, t = k // 2, k - k // 2
    comparison = (n + comb(2 * s, s) * comb(2 * t, t)) // 2
    require(comparison >= storage, f"comparison bound too small at {k=}")
    require((comparison == storage) == (k <= 2), f"unexpected equality at {k=}")
    return 2 * k + 1, n, comparison, storage, rank


if __name__ == "__main__":
    print("dimension", "vertices", "comparison_upper", "binary_storage", "binary_broadcast", sep="\t")
    for dimension_index in range(1, 7):
        print(*verify(dimension_index), sep="\t")
