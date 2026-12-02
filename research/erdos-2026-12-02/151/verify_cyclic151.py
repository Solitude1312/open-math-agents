from pathlib import Path
from math import gcd,comb
from itertools import combinations
import json
root=Path(__file__).parent
total=orbits=nonindep=0
for n in range(40,47):
 reps=json.loads((root/f'cyclic151-{n}-10.json').read_text())
 used=set()
 for ds,w,kind,count in reps:
  assert len(w)==len(set(w))==10 and all(0<=v<n for v in w)
  nbr=set(ds)|{n-d for d in ds}
  assert len(nbr)<10
  adj=[{(v+d)%n for d in nbr} for v in range(n)]
  # Enumerate nontrivial cliques in the proposed witness by intersecting neighbor sets.
  def check(curr, neighbors, rest):
   if len(curr)>=2: assert neighbors, (n,ds,curr)
   for j,v in enumerate(rest):
    if v in neighbors: check(curr+[v],neighbors & adj[v],rest[j+1:])
  check([],set(range(n)),w)
  mem={tuple(sorted({min(h*d%n,(-h*d)%n) for d in nbr})) for h in range(1,n) if gcd(h,n)==1}
  assert len(mem)==count and not used.intersection(mem)
  used.update(mem)
 pairs=(n-1)//2
 expected=sum(comb(pairs,k)*(1+(n%2==0 and 2*k+1<10)) for k in range(5))
 assert len(used)==expected
 total+=expected;orbits+=len(reps);nonindep+=sum(r[2]!='independent' for r in reps)
print('verified',total,'low-degree circular-distance sets;',orbits,'unit orbits;',nonindep,'nonindependent witnesses')
