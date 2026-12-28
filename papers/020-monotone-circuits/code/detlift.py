"""Finite exact checks for details of the index-lifting proof. No asymptotic inference."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod

def cells(mask, n):
    return [i for i in range(n) if (mask >> i) & 1]

def posterior():
    # Tag x agrees with D off the past mask. Two tags may have the same D.
    past = 16
    prior = {(3, 3):Q(1,8), (3,19):Q(1,12), (5,21):Q(1,7),
             (6,6):Q(2,13), (8,24):Q(1,9), (0,16):Q(1,6)}
    rates = (Q(1,5), Q(2,7), Q(3,8), Q(5,9))
    def plant(d):
        return prod(rates[i] for i in cells(d,4))
    def mass(b):
        return prod(r if b&(1<<i) else 1-r for i,r in enumerate(rates))
    assert 0<sum(prior.values())<1
    before, after, kept = Counter(), Counter(), Counter()
    for b in range(16):
        by_mask = Counter()
        for (d,x),w in prior.items():
            assert d | past == x | past
            u = b | d
            weights = {(t,z):v/plant(t) for (t,z),v in prior.items() if not (t & ~u)}
            normal = sum(weights.values())
            assert normal>0
            for (t,z),a in weights.items():
                h = t & d
                v = w*a/normal
                assert z & ~(past|b|h) == 0
                before[t,z] += mass(b)*v
                after[h,z] += mass(b)*v
                if h.bit_count()<=1:
                    by_mask[h,z] += v
                    kept[h,z] += mass(b)*v
        for j in range(16):
            assert (sum(v for (h,x),v in by_mask.items() if not (j & ~h))
                  <=sum(v for (d,x),v in prior.items() if not (j & ~d)))
    def tag_weights(c):
        out = Counter()
        for (f,x),v in c.items():
            out[x] += v
        return out
    assert before==prior
    assert after!=prior
    assert tag_weights(after)==tag_weights(prior)
    assert tag_weights(kept)<=tag_weights(prior)
    print("posterior: all 16 masks, 16 subset bounds, averaging and tag coverage verified")
    print("joint law *after* intersection differs, total variation =", sum(abs(prior.get(k,0)-after[k]) for k in set(prior)|set(after))/2)

def parity():
    p,eta = Q(1,7),Q(1,30)
    r = (1-p)*(1-eta)
    for k in range(2,8):
        even = [x for x in range(2**k) if x.bit_count()%2==0]
        ent = {}
        for a in range(2**k):
            count=Counter(x&a for x in even)
            assert len(set(count.values()))==1
            ent[a]=len(count).bit_length()-1
            assert len(count)==2**ent[a]
        mi=0
        for mask in product(range(3),repeat=k):
            u=sum((s==1)<<i for i,s in enumerate(mask))
            v=sum((s==2)<<i for i,s in enumerate(mask))
            weight=prod([1-p-r,p,r][s] for s in mask)
            info=ent[u]+ent[v]-ent[u|v]
            assert info==int(bool(u and v and u|v==2**k-1))
            mi+=weight*info
        assert mi==(p+r)**k-p**k-r**k
    print("parity: exact projected entropies and conditional information verified for k=2,...,7")

def exponents():
    num=0
    for i in range(1,200):
        d=Q(i,100)
        for j in range(1,100):
            s=d*Q(j,200)
            a=(s+d/2)/2
            x=min((a-s)/4,(d-2*a)/12,(1-a)/10)
            R,R1,R2=1-a,1-a+x,1-a+2*x
            p,q=-R+x,-R+2*x
            B,t,L=R-3*x,R-4*x,R-5*x
            assert 0<L<t<B<R<R1<R2<1
            assert 1-R2>s
            assert p+2-d<L and L+R2>2-d
            assert q+B<0 and p < -x/8
            assert min(q+R,p+R-x/2,q+R2,p+R1,q+R1-x/2)>0
            num+=1
    print("parameters: all power gaps verified on",num,"exact rational pairs")

if __name__=="__main__":
    posterior()
    parity()
    exponents()
