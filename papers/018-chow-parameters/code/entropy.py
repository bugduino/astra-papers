"""Finite tests for the symmetrized density in Lemma 4.1. Python 3.10+."""
from itertools import product
from fractions import Fraction as Q
from math import comb


def test(biases):
    # Histories in the input list have equal probability, with repeats allowed.
    h = len(biases)
    assert sum(biases) == 0 and max(map(abs, biases)) <= 1
    second = sum(v*v for v in biases) / h
    for n in range(1, 7):
        total = 0
        for hist in product(biases, repeat=n):
            # Coefficients of the conditional probability generating function.
            a = [Q(1)]
            for b in hist:
                p = (1+b)/2
                a = [(1-p)*x+p*y for x,y in zip(a+[0],[0]+a)]
            assert sum(a) == 1
            total += sum(x*x*2**n/comb(n,j) for j,x in enumerate(a))
        assert total / h**n == sum(second**k for k in range(n+1))
    print('Exact identity for', ', '.join(map(str, biases)), 'and N = 1 to 6')


if __name__ == '__main__':
    for a in ((0,), (-1, 1), (-1, 0, 1), (-1, Q(1,3), Q(2,3)),
              (-1, Q(-1,4), Q(1,2), Q(3,4))):
        test(list(map(Q, a)))
