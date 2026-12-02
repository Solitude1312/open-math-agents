"""Rebuild infinity clauses using explicit translates of monochromatic lines."""
import json
from pathlib import Path
from itertools import combinations
from pysat.solvers import Solver
from math import comb
base=Path(__file__).parent;q=11
def shear(p,i):
 x,y=p;return ((x+i)%q,(y+x*i+6*i*i)%q)

def check(T):
 s=len(T)
 root=[(x,y) for y in T for x in range(q)]
 idx={p:1+i for i,p in enumerate(root)}
 blocks=[{shear((x,k),i) for x in range(q)} for i in range(1,q) for k in range(q) if k not in T]
 forbidden={frozenset((x,y)) for line in blocks for x,y in combinations(line,2)}
 compat={p:{v for v in root if frozenset((p,v)) in forbidden} for p in root}
 cs=[]
 def visit(prefix,candidates):
  if len(prefix)==s:cs.append([idx[v] for v in prefix]);return
  while len(candidates)>=s-len(prefix):
   a,*candidates=candidates
   visit(prefix+[a],[b for b in candidates if b in compat[a]])
 visit([],root)
 clause_count=len(cs)
 for seed in range(q):
  group={shear((0,seed),i) for i in range(q)}
  assert len(group)==q
  cs.extend([-idx[a],-idx[b]] for a,b in combinations(group.intersection(root),2))
 with Solver(name='glucose42',bootstrap_with=cs) as solver: verdict=solver.solve()
 return verdict,clause_count

for s in range(4,11):
 data=json.loads((base/f'first-11-{s}.json').read_text())
 covered=set()
 for row in data:
  T=row['strip']
  assert check(T)==(row['sat'],row['forced'])
  orbit={tuple(sorted((x*a+b)%q for x in T)) for a in (1,3,4,5,9) for b in range(q)}
  assert covered.isdisjoint(orbit)
  covered.update(orbit)
 assert len(covered)==comb(q,s)
 print(s,'orbits',len(data),'surviving',sum(x['sat'] for x in data),'total shapes',len(covered))
