from functools import cache
from itertools import combinations
from math import gcd, isqrt, prod
import sys,time

@cache
def factors(n):
    f=[];p=2
    while p*p<=n:
        if n%p==0:
            f.append(p)
            while n%p==0:n//=p
        p=3 if p==2 else p+2
    if n>1:f.append(n)
    return tuple(f)

def rad(n):return prod(factors(n))
def supported(n,S):
    z=prod(S)
    while n>1:
        g=gcd(z,n)
        if g==1:return False
        n//=g
    return True

@cache
def pell_minimum(D):
    c=isqrt(D)
    assert c*c!=D
    m=0;d=1;a=c;p0,p1,q0,q1=1,a,0,1
    while p1*p1-D*q1*q1!=1:
        m=d*a-m;d=(D-m*m)//d;a=(c+m)//d
        p0,p1=p1,a*p1+p0;q0,q1=q1,a*q1+q0
    return p1,q1

def powers(a,n,mod=0):
    # (a+sqrt(a^2-1))^n = x+y*sqrt(a^2-1).
    x,y,u,v=1,0,a,1
    D=a*a-1
    if mod:D%=mod;u%=mod
    while n:
        if n&1:
            x,y=x*u+y*v*D,x*v+y*u
            if mod:x%=mod;y%=mod
        n//=2
        if n:
            u,v=u*u+v*v*D,2*u*v
            if mod:u%=mod;v%=mod
    return x,y

def smooth_extension(T,q,S):
    if q==2:
        if supported(2*T,S):return 2*T*T-1
        return None
    smoothpart=1
    for l in S:
        mod=l
        while powers(T,q,mod)[1]==0:
            smoothpart*=l;mod*=l
    if (T.bit_length()-1)*(q-1)>=smoothpart.bit_length():return None
    X,Y=powers(T,q)
    return X if smoothpart==Y else None

def centers(S):
    Ds=[1]
    for p in S:Ds+=[p*d for d in Ds]
    qs=sorted(set([2]+[q for l in S for q in factors(l*l-1)]))
    for D in Ds[1:]:
        t,y=pell_minimum(D)
        if not supported(y,S):continue
        pending=[(t,0)]
        while pending:
            t,j0=pending.pop()
            yield t
            for j in range(j0,len(qs)):
                T=smooth_extension(t,qs[j],S)
                if T is not None:pending.append((T,j))

def run(L,r=1):
    start=time.time();ct=cand=0;hits=[]
    for v in range(2,L+1):
        lo=factors(v**r-1);hi=factors(v**r-(-1)**r);S=tuple(sorted(set(lo+hi)))
        for t in centers(S):
            ct+=1
            if t%v or t<=v or not supported(t-1,lo) or not supported(t+1,hi):continue
            cand+=1
            u=t//v;s=u**r*t
            if supported(s-1,lo) and supported(s+1,hi):
                # No general factorization of the potentially huge s is needed.
                sig=lambda n:tuple(p for p in S if n%p==0)
                if sig(t-1)==sig(s-1) and sig(t+1)==sig(s+1):
                    hits.append((v,u,t,s))
    print("r",r,"cofactor_limit",L,"centers",ct,"eligible_t",cand,"hits",hits,
          "Pell equations",pell_minimum.cache_info(),"seconds",round(time.time()-start,3),flush=True)
def paired_rails(L):
    from itertools import combinations
    from collections import defaultdict
    seen=set();neighbors=set();full=set();mx=0;mx_pair=0
    for v in range(2,L+1):
        S=tuple(sorted(set(factors(v-1)+factors(v+1))))
        if S in seen:continue
        seen.add(S);fib=defaultdict(list)
        for t in centers(S):
            mx=max(mx,t)
            fib[tuple(p for p in S if (t-1)%p==0),tuple(p for p in S if (t+1)%p==0)].append(t)
        for ts in fib.values():
            for t,s in combinations(sorted(ts),2):
                neighbors.add((t,s));mx_pair=max(mx_pair,s)
                c=gcd(t,s);tp=t;sp=s
                while gcd(tp,c)>1:tp//=gcd(tp,c)
                while gcd(sp,c)>1:sp//=gcd(sp,c)
                if tp==sp==1:full.add((t,s))
    print("support families",len(seen),"outer-matching pairs",len(neighbors),
          "largest center",mx,"largest paired center",mx_pair,"full",sorted(full),
          "sample outer pairs",sorted(neighbors)[:10],flush=True)
if __name__=='__main__':
    if sys.argv[1]=="pairs":paired_rails(int(sys.argv[2]))
    else:run(*(int(a) for a in sys.argv[1:]))