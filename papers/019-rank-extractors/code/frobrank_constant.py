"""Exact arithmetic checks on the optional constant-fraction estimate."""
from fractions import Fraction
from math import prod
from collections import Counter
from frobrank import binary_rank

def gaussian(n,j):
    if j>n: return 0
    return prod((1<<n)-(1<<i) for i in range(j))//prod((1<<j)-(1<<i) for i in range(j))

def lower(k):
    return 1-gaussian(k,1)+2*gaussian(k,2)-8*gaussian(k,3)

def uniform(d):
    x=Fraction(1,1<<d)
    exact=1-gaussian(d,1)*x+2*gaussian(d,2)*x**2-8*gaussian(d,3)*x**3
    assert exact==Fraction(2,7)+x/3+8*x**3/21
    return exact

for d in range(129):
    assert uniform(d)>=Fraction(2,7)
    assert lower(d)<=(d==0)
bound=Fraction(119,120)*(Fraction(2,7)-Fraction(11,1024))
assert bound>Fraction(1,4)
print("Checked Gaussian formulas for 0 <= d <= 128. Combined lower bound",bound)
for d in range(1,5):
    count=Counter()
    for x in range(1<<(d*d)):
        k=d-binary_rank((x>>(i*d)) & ((1<<d)-1) for i in range(d))
        count[k]+=1
    n=sum(count.values())
    assert Fraction(sum(lower(k)*v for k,v in count.items()),n)==uniform(d)
    print("Uniform square dimension",d,"cases",n,"success",Fraction(count[0],n),"lower bound",uniform(d))
