"""Small and boundary-parameter checks by exact arithmetic."""
from math import comb
from fractions import Fraction as Q

def ceil_log2(x):
    return (x-1).bit_length()

assert 2*15**16 < 16**16
for d in range(1,513):
    assert 2*(2*d-1)**d >= (2*d)**d
print("Local Bernoulli and deletion estimates passed through d=512.")

pairs=0
for m in list(range(1,1000))+[2**a+s for a in range(10,256) for s in (-1,0,1)]:
    ds = set(range(1,min(128,m)+1)) | {m, (m+1)//2, m-1}
    for d in ds-{0}:
        k=m
        for i in range(2):
            l=ceil_log2(16*d*k+1)
            n=(k+l-1)//l
            assert 2**l<=32*d*k+2
            assert 2*d*(8*n-1)+d<16*d*n<=2**l-1
            assert d*(n-1)<(d+1)*n
            assert l<=5*k and l*n<=6*k
            if i==0: l1=l
            k=2*d*l
        if l>d:
            assert 2**l<=128*d*d*l1
            assert d<=max(15,14+2*ceil_log2(l1))
        pairs+=1
print("Both revised folded transitions passed on",pairs,"parameter pairs.")

assert 33**32<=4*32**32
for A in range(128,8193):
    l=(2*A+2)//3
    assert A-l==A//3 and A//3>=20
    assert l-128*(l//32+1)<=-2*A
    assert 32*A-25*l<=32*(A//2)
    if A<2048:
        assert sum(comb(l,v) for v in range(l//32+1)) * 2**(A-l)<=2**(A//2)
for A in (2**a for a in range(8,28)):
    i,j = 3*A//2-1,3*A//4-1
    assert i//2==j and j>=128 and 1-A//2+j//2==-A//8
    assert 1-A//2-2*i==3-7*A//2
    assert 1-A//2-2*j==3-2*A
assert 17<2**5
print("Tree rounding, widths and recursive losses passed.")

for r in range(1025):
    q=(r+63)//64*64
    assert q-r+34<=98<128
    r1=abs(r-512)+34
    assert r1<=546
    low,high=0,r1
    assert max(abs(low-256),abs(high-256))+34<=324<512

for s in (128,129,130,511,512,513,1024,1025):
    for a in (2**i for i in range(32)):
        z=a//2
        A=7+s+16*z
        assert A>=128
        assert A//2-s-16*z==(7-s)//2-8*z<=-2*a
        assert -2*A+16*(a-z)<=10-2*s-8*a
    for j in range(16385):
        w=0 if not j else 1<<(j.bit_length()-1)
        assert j-s-16*w<=-11-j
    for delta in (Q(1,2),Q(1,64),Q(1,2**40),Q(1,2**240)):
        if Q(1,127*2**(2*s-10))>delta/2: continue
        etaA,etaT=delta/1024,delta/2**(s+3)
        assert 4*64*etaA+2*2**s*etaT==delta/2
        assert Q(1,127*2**(2*s-10))+4*64*etaA+2*2**s*etaT<=delta
print("Rank envelope, delivery widths, lag exponent, filtration and failure allocations passed.")
