"""Search disjoint interval LCM collisions by certified rational approximants."""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm, prod
import sys,time

def iroot(z,k):
    if z<2:return z
    a=1<<((z.bit_length()+k-1)//k)
    while True:
        b=((k-1)*a+z//a**(k-1))//k
        if b>=a:return a
        a=b

def ratio_pool(k):
    groups=[]
    for p in range(2,k):
        if any(p%i==0 for i in range(2,isqrt(p)+1)):continue
        blocks=[];q=p
        while q<k:blocks.append(q);q*=p
        vals={sum(max(0,(n+k)//q-n//q-1) for q in blocks) for n in range(blocks[-1])}
        ds={u-v for u in vals for v in vals}
        groups.append([Fraction(p**max(0,d),p**max(0,-d)) for d in ds])
    return sorted(R for e in product(*groups) if (R:=prod(e))>1)

def divup(x,y):return -(-x//y)

def approximants(a,b,limit,C):
    # Enumerate all positive reduced P/Q with Q <= limit and
    # |a/b-P/Q| < C/Q^2.  Use the convergents bracketing the denominator.
    num,den=a,b
    pm,pp,qm,qq=0,1,1,0
    convergents=[]
    while den:
        h,r=divmod(num,den);num,den=den,r
        pm,pp,qm,qq=pp,h*pp+pm,qq,h*qq+qm
        convergents.append((pp,qq))
        if qq>2*limit:break
    seen=set()
    for j,(p,q) in enumerate(convergents):
        if j: u,v=convergents[j-1]
        else: u,v=1,0
        if q<=limit and (p,q) not in seen:
            seen.add((p,q));yield p,q
        nxt=convergents[j+1][1] if j+1<len(convergents) else 2*limit+1
        for h in range(-2*C-1,2*C+2):
            if h==0:continue
            # Denominator between q and nxt/2, or between q/2 and q.
            # The former class uses |h| <= C*q/Q + Q/nxt.
            upper1=min(limit,nxt//2,(2*C*q)//(2*abs(h)-1))
            ranges=((q,upper1),(max(1,divup(q,2)),min(q,limit)))
            for low,high in ranges:
                for f in range(divup(low-h*v,q), (high-h*v)//q+1):
                    y=f*p+h*u; x=f*q+h*v
                    if y<=x or gcd(h,f)!=1:continue
                    if abs(a*x-b*y)*x>=b*C or (y,x) in seen:continue
                    seen.add((y,x));yield y,x

def classify(k,R,limit):
    A,B=R.numerator,R.denominator
    scale=10**6*(limit+1)**2
    z=iroot((A*scale**k)//B,k)
    proxy=Fraction(z,scale)
    alpha_upper=Fraction(z+1,scale)
    # True approximant bound for X>=2k (see accompanying notes).
    cm=Fraction(2*(k*k-1),9)*(alpha_upper-1/alpha_upper)
    C=(cm.numerator//cm.denominator)+2
    candidates=0;identities=[]
    shifts=range(1-k,k,2)
    def F(t):return prod(t+s for s in shifts)
    for y,x in approximants(proxy.numerator,proxy.denominator,limit,C):
        if y<=x or B*y**k>=A*x**k:continue
        lo=max(1,divup(2*k,x),divup(2*k,y-x))
        if lo*x>limit:continue
        candidates+=1
        def comp(g):return B*F(g*y)-A*F(g*x)
        value=comp(lo)
        if value<0:continue
        hi=lo
        while value>0 and hi*x<=limit:
            hi*=2;value=comp(hi)
        while lo<hi:
            mid=(lo+hi)//2
            if comp(mid)>0:lo=mid+1
            else:hi=mid
        g=lo
        if g*x<=limit and comp(g)==0 and (g*x-k-1)%2==0 and (g*y-k-1)%2==0:
            m=(g*y-k-1)//2;n=(g*x-k-1)//2
            equal=lcm(*range(m+1,m+k+1))==lcm(*range(n+1,n+k+1))
            identities.append((n,m,equal))
    return candidates,identities

def run(start,end,power):
    lim=10**power
    for k in range(start,end+1):
        tm=time.time();rs=ratio_pool(k);count=0;hits=[]
        for n in range((k+1)//2):
            earlier=lcm(*range(n+1,n+k+1))
            for m in range(n+k,k*(2*n+k+1)+1):
                if earlier==lcm(*range(m+1,m+k+1)):hits.append((n,m,True))
        for r in rs:
            t,l=classify(k,r,lim);count+=t;hits+=l
        print(k,len(rs),count,hits,round(time.time()-tm,2),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))