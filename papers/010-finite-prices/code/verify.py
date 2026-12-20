"""Small independent checks for Study 010. Run with Python 3.9 or newer."""
from collections import Counter
from itertools import product
from math import prod


def bits(n, w):
    assert 0 <= n < 2**w
    return tuple((n >> j) & 1 for j in reversed(range(w)))


def prefix(length, clauses, skip=(), fill=0):
    w, v = length.bit_length(), (4 * length).bit_length()
    data = bits(len(skip), w) + bits(len(clauses), w) + skip
    for clause in clauses:
        assert len(clause) == 3
        for sign, index in clause:
            data += (sign,) + bits(index, v)
    assert len(data) <= length
    return data + (fill,) * (length - len(data))


def flagged(q, x, flag):
    if len(x) != 4 * len(q):
        return False
    if not flag:
        return not any(q + x)
    pos = 0

    def read(w):
        nonlocal pos
        a = 0
        for digit in q[pos:pos + w]:
            a = 2 * a + digit
        pos += w
        return a

    w, v = len(q).bit_length(), len(x).bit_length()
    skip, count = read(w), read(w)
    pos += skip
    if pos + count * 3 * (1 + v) > len(q):
        return False
    for _ in range(count):
        ok = False
        for _ in range(3):
            sign, index = read(1), read(v)
            if not 1 <= index <= len(x):
                return False
            ok |= x[index - 1] != sign
        if not ok:
            return False
    return True


def check_sat():
    length = 256
    zero = (0,) * (4 * length)
    assert flagged((0,) * length, zero, 0)
    assert not flagged((1,) * length, zero, 0)
    assert not flagged((0,) * length, (1,) + zero[1:], 0)
    assert flagged(prefix(length, []), zero, 1)
    assert not flagged((1,) * length, zero, 1)
    assert not flagged((0,), (0,) * 4, 1)
    for index in (0, len(zero) + 1):
        # The first literal is true. The malformed second one must still fail.
        assert not flagged(prefix(length, [((1, 1), (0, index), (1, 2))]), zero, 1)
    assert flagged(prefix(length, [((1, len(zero)),) * 3]), zero, 1)

    tests = 0
    for table in product(range(2), repeat=4):
        # One forbidden triple per input pair forces the output of this gate.
        clauses = [((a, 1), (b, 2), (1 - table[2 * a + b], 3))
                   for a, b in product(range(2), repeat=2)]
        for target, pad in product(range(2), repeat=2):
            pinned = clauses + [((1 - target, 3),) * 3]
            q = prefix(length, pinned, (1, 0, 1) if pad else (), pad)
            for a, b in product(range(2), repeat=2):
                allowed = []
                for out in range(2):
                    x = (a, b, out) + (pad,) * (len(zero) - 3)
                    if flagged(q, x, 1):
                        allowed.append(out)
                assert allowed == ([target] if table[2 * a + b] == target else [])
                tests += 1
    print(f"Flagged SAT: {tests} projected fibers for all 16 binary gates, parser edges passed")


def check_prices():
    # H = (1, 1). The last two coordinates encode the sum, low bit first.
    words = [y + bits(sum(y), 2)[::-1] for y in product(range(2), repeat=2)]
    t, n = 2, 4
    u2 = 8 * t
    u1, u0 = 4 * t * u2, (4 * t)**2 * u2
    ell = (t * u1, t * u2)
    rho = u0 + t * u0
    pin = 2 * n * rho + 1
    tests = 0
    for y, indices, b, e, jitter in product(
            words, product(range(2), repeat=2), (0, t * u0 - 1),
            product(*[(0, h - 1) for h in ell]), product(range(t), repeat=2)):
        sign = [2 * bit - 1 for bit in y]
        x = [b + 4 * t * sign[i] + jitter[i] for i in range(2)]
        for j, i in enumerate(indices):
            x[i] += (ell[j] + e[j]) * sign[i]
        assert max(map(abs, x)) <= rho
        x.extend(pin * v for v in sign[2:])
        score = lambda w: sum(a * b for a, b in zip(x, w))
        assert all(score(y) > score(w) for w in words if w != y)
        tests += 1
    print(f"Finite prices: {tests} exact maximizer checks, including repeated positions")


def check_ternary():
    blank = None

    def kernel(x, y, z):
        return sum((x in (blank, i)) * (y in (blank, i)) *
                   ((i == z) - (i is blank)) for i in [blank, 0, 1, 2])

    tests = 0
    for a, b, j, k in product(range(2), range(2), range(3), range(3)):
        left = [j if h == a else blank for h in range(2)]
        right = [blank if h == b else k for h in range(2)]
        for address in product(range(3), repeat=2):
            got = prod(kernel(x, y, z) for x, y, z in zip(left, right, address))
            assert got == int(a == b and address[a] == j and address[1 - b] == k)
            tests += 1
    print(f"Ternary contraction: {tests} coefficients checked within and across lists")


def check_rounding():
    for m in range(1, 257):
        counts = Counter(j % m for j in range(2**m.bit_length()))
        assert len(counts) == m and max(counts.values()) <= 2
    print("Fair bits: every raw seed has one or two preimages for product sizes 1 to 256")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    check_sat()
    check_prices()
    check_ternary()
    check_rounding()
