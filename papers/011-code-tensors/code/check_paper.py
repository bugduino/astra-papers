"""Small independent checks. These are examples and are not asymptotic proofs."""
from itertools import product, combinations
from collections import defaultdict, Counter
from fractions import Fraction as F
from math import comb

def restrict(x, rows):
    return tuple(x[i] for i in rows)
def tuples(q, m):
    return product(range(q), repeat=m)
def half(code, q, r):
    assert len(code) == q ** r
    for A in combinations(range(2*r),r):
        assert len({restrict(x,A) for x in code}) == q ** r

def intro():
    code = [(a,b,(a+b)%3,(a-b)%3) for a,b in tuples(3,2)]
    half(code,3,2)
    for weights in tuples(3,3):
        for row in (1,2,3):
            assert [sum(weights[x[0]]**2 for x in code if x[row] == b)
                    for b in range(3)] == [sum(a*a for a in weights)]*3
    print('Opening example: all half projections and 81 weighted marginals.')

def project():
    # Extended evaluation code of quadratics over F5, including infinity.
    q=5
    code=[tuple((a+b*i+c*i*i)%q for i in range(5))+(c,) for a,b,c in tuples(q,3)]
    half(code,q,3)
    cases=0
    for j in range(6):
        for A in combinations(range(6),j):
            J=tuple(i for i in range(6) if i not in A)
            if j <= 3:
                rows={restrict(x,J):restrict(x,A) for x in code}
                assert len(rows)==len(code)
                assert set(Counter(rows.values()).values())=={q**(3-j)}
                zero=tuple(0 for _ in A)
                H=[y for y,u in rows.items() if u==zero]
                cols=defaultdict(set)
                for y,u in rows.items():
                    cols[u].add(y)
                # Compare the compression projector to the row shifts on its support.
                for y,u in rows.items():
                    assert {tuple((a+b)%q for a,b in zip(y,h)) for h in H}==cols[u]
            if j>4: continue
            for pins in combinations(A,j//2):
                for letters in tuples(q,len(pins)):
                    sub=[restrict(x,J) for x in code if restrict(x,pins)==letters]
                    if len(J)%2==0:
                        half(sub,q,len(J)//2)
                    else:
                        for b in range(q):
                            half([y[1:] for y in sub if y[0]==b],q,len(J)//2)
                    cases+=1
    print('Extended F5 code: all compressions with j <= 3 and',cases,'balanced pin choices.')

def selector():
    # Test the count selector by exact binomial products including p = 1.
    trials=0
    for p in (F(1,100),F(1,8),F(1,2),F(9,10),F(1)):
        b=p*F(3,4)
        k=1
        while 4*b**k>=p**k: k+=1
        P=p**k
        for n in range(1,41):
            bad=F(0)
            kept=F(0)
            for l in range(n+1):
                u=P**l*(1-P)**(n-l)
                cost=b**(k*l)
                if cost<=u: kept+=comb(n,l)*cost
                else: bad+=comb(n,l)*u
            assert bad+kept < 1
            trials+=1
    print('Exact pattern costs and discarded masses checked in',trials,'cases.')
if __name__=='__main__':
    intro()
    project()
    selector()
