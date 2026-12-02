import ast,math,re,sys,time
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from collections import Counter
from functools import lru_cache
import numpy as np
primes=[i for i in range(2,98) if all(i%j for j in range(2,i))]
def ver(P,M,t):
 exps=(10,6,4,3,3)
 V=math.prod(p**e for p,e in zip(P,exps))
 small=[h for h in range(4,M+1) if M%h==0 and all((h+1)%j for j in range(2,math.isqrt(h+1)+1))]
 data=Counter();tc=math.prod(F(p,p-1) for p in P if p!=2)
 # Start with ALL smooth reciprocals. Deduct the entire bounded box
 # from unknown tail and assign admissible box terms by gcd bucket.
 powers=[[p**j for j in range(1 if p==2 else 0,e+1)] for p,e in zip(P,exps)]
 for factors in product(*powers):
  h=math.prod(factors);tc-=F(1,h)
  if h<4 or h in small or any(h+1>p and (h+1)%p==0 for p in primes):continue
  data[math.gcd(h,M)]+=F(1,h)
 bucket=sorted(set(data)|set(small))
 l=math.lcm(t.denominator,tc.denominator,*[v.denominator for v in data.values()])
 coeff=[g*int(l*data[g]) for g in bucket]
 cuts={h: [np.arange(r,M,h) for r in range(h)] for h in small}
 # Placement x_i in Z/h_i. Candidate r and s are equivalent precisely when
 # a single unit u makes all new minus old differences transform mod pair gcd
 # and u preserves the old pairwise equalities; the generalized CRT gives b.
 units=tuple(i for i in range(1,M) if math.gcd(i,M)==1)
 visits=0
 def f(pos,oldL,avail,group):
  nonlocal visits
  visits+=1
  rem=small[len(pos):]
  k=[int(avail.reshape(-1,g).sum(axis=0).max()) for g in bucket]
  val=int(tc*l)*M+l*(M-int(avail.sum()))+sum(x*y for x,y in zip(k,coeff))+l*sum(k[bucket.index(d)] for d in rem)
  if val<t*l*M:return True
  if not rem:return False
  h=rem[0];g=math.gcd(oldL,h)
  # translations preserving all old residues are multiples of oldL.
  remr=set(range(g));prev=[(math.gcd(a,h),r) for a,r in zip(small,pos)]
  while remr:
   r=min(remr);remr.remove(r)
   if prev:
    for z in list(remr):
     if any(all((z-r0-u*(r-r0))%e==0 for e,r0 in prev) for u in group):remr.remove(z)
   newg=tuple(u for u in group if all((1-u)*(r-r0)%e==0 for e,r0 in prev))
   v=avail.copy();v[cuts[h][r]]=False
   if not f(pos+(r,),math.lcm(oldL,h),v,newg):return False
  return True
 yes=f((),1,np.ones(M,dtype=bool),units)
 return yes,visits
if __name__=='__main__':
 path=Path(__file__).with_name('rankall5.txt')
 cert={}
 for line in path.read_text().splitlines():
  kind,x,tail=re.fullmatch(r'(stop|leaf) (\([^\)]+\)) (.+)',line).groups();S=ast.literal_eval(x)
  pp=tail.split()
  cert[S]=(kind,None if kind=='leaf' else int(pp[0]),F(1) if kind=='leaf' else F(pp[1]))
 def checktree(P):
  kind,np0,t=cert.pop(P);h=5-len(P)
  assert (h==0)==(kind=='leaf')
  if h:
   pp=[x for x in primes if x>=np0][:h]
   assert len(pp)==h and pp[0]==np0
   cost=math.prod(F(v,v-1) for v in P[1:])*(math.prod(F(v,v-1) for v in pp)-1)
   assert t==1-cost
   for q in primes:
    if P[-1]<q<np0:checktree(P+(q,))
  M=(16*(9 if 3 in P else 1)*(5 if 5 in P else 1))
  yn,n=ver(P,M,t);print(P,yn,n,flush=True);assert yn
 checktree((2,));assert not cert
