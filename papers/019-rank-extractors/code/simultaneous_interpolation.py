"""Finite-chart check for the simultaneous extension of the potential cut.
The point set can be restricted arbitrarily, so we take a 3-dimensional slice
of the product chart for t=3 lines in F4^3. Python 3.10+ standard library.
"""
from functools import lru_cache, reduce
from itertools import product
from fractions import Fraction
from random import Random
from operator import and_, or_

def mul(x,y):
    # v = v0 + alpha*v1 with alpha^2 = alpha+1.
    return (0,x,(0,2,3,1)[x],(0,3,1,2)[x])[y]

def power(x,e):
    return reduce(mul,[x]*e,1)

def mono(p,e):
    return reduce(mul,(power(x,a) for x,a in zip(p,e)),1)

def bitplanes(values):
    return (sum((x&1)<<i for i,x in enumerate(values)),
            sum((x>>1)<<i for i,x in enumerate(values)))

def line(r,v):
    return reduce(lambda a,b: a^b, (x for j,x in enumerate(v) if (r>>j)&1),0)

def triple(pt):
    x,y,z = pt
    return ((1,x,0),(0,1,y),(z,0,1))

pts=list(product(range(4),repeat=3))
full=(1<<len(pts))-1
monos=[[] for _ in range(10)]
for e in pts: # all functions have representatives of individual degrees <=3
    monos[sum(e)].append(bitplanes([mono(p,e) for p in pts]))

@lru_cache(None)
def hilbert(subset):
    # F4 row elimination with bit planes and pivot highest nonzero coordinate.
    basis={}
    heights=[]
    for group in monos:
        for a,b in group:
            a,b=a&subset,b&subset
            while a|b:
                pivot=(a|b).bit_length()-1
                lead=((a>>pivot)&1)+2*((b>>pivot)&1)
                if lead==2: a,b=a^b,a # multiply by alpha+1
                if lead==3: a,b=b,a^b # multiply by alpha
                if pivot not in basis:
                    basis[pivot]=a,b
                    break
                x,y=basis[pivot]
                a,b=a^x,b^y
        heights.append(len(basis))
    assert heights[-1]==subset.bit_count()
    return heights

def potential(heights):
    lam=Fraction(5,6)
    return sum(h*lam**n for n,h in enumerate(heights)) + heights[-1]*lam**10/(1-lam)

def main():
    success=[]
    switches=0
    for M in product(range(8),repeat=2):
        each = [[sum(int(line(row,triple(p)[j])!=0)<<i for i,p in enumerate(pts))
                 for row in M] for j in range(3)]
        supports=[reduce(and_,comb) for comb in product(*each)]
        good=reduce(or_,supports)
        assert good==reduce(and_,(a|b for a,b in each))
        switches+=int(0<good<full and good not in supports)
        success.append(good)
    assert switches>0
    min_good=min(sum((mask>>i)&1 for mask in success) for i in range(len(pts)))
    assert Fraction(min_good,64)>=Fraction(1,128)
    rand=Random(1701)
    sets={full,0}
    for size in range(1,64):
        sets.add(sum(1<<i for i in rand.sample(range(64),size)))
    worst=0
    for subset in sorted(sets):
        before=hilbert(subset)
        after=[hilbert(subset&~mask) for mask in success]
        # Check the sharper inequality using the actual minimum success on the
        # chart slice. From degree 12 onward both sides have stabilised.
        for n in range(13):
            lower=min_good*before[n-3] if n>=3 else 0
            assert 64*before[min(n,9)]-sum(h[min(n,9)] for h in after)>=lower
        if subset:
            worst=max(worst,sum(potential(h) for h in after)/(64*potential(before)))
    assert worst<=1-Fraction(min_good,128)
    print(f'{len(sets)} subsets of 64 F4 triples, all 64 binary 2x3 maps, '
          'every degree checked up to stabilisation.')
    print(f'{switches} tests with nonempty failure and success sets require changing '
          'the product of minors across successful points.')
    print(f'Minimum pointwise successes {min_good}/64, largest expected '
          f'potential ratio {worst}.')
if __name__=='__main__': main()
