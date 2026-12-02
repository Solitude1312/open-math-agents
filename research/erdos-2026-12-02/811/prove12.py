"""Construct short checkable universal blockers for the 12-type cyclic template."""
from itertools import product
from pathlib import Path
import json
q=12
allwords=set(product(range(6),repeat=q//2))
blocks=[]
def entry(a,b):
 if a==q:return (b,None)
 if b==q or a==b:return (a,None)
 d=(b-a)%q
 return (a,d-1) if d<=6 else (b,11-d)
def walk(w):
 p={}
 for a,b,c in product(range(13),repeat=3):
  v=(0,a,b,c)
  if v.count(12)>1:continue
  cs=[];ids=set()
  for i,j in zip(v,v[1:]):
   z,k=entry(i,j);cs.append((z+(0 if k is None else w[k]))%6)
   if k is not None:ids.add(k)
  if len(set(cs))!=3:continue
  m=sum(1<<x for x in cs);used=(12 in (a,b))
  for other in ([False,True] if not used else [False]):
   r=p.get((c,63-m,other))
   if r:
    z,ids2=r
    return (list(v)+[z[2],z[1]],sorted(ids|ids2))
  p.setdefault((c,m,used),(v,ids))
 raise AssertionError(('missing witness',w))
while allwords:
 w=min(allwords);cycle,ids=walk(w)
 fixed={i:w[i] for i in ids}
 blocks.append((sorted(fixed.items()),cycle))
 allwords.difference_update(tuple(v) for v in product(*[[w[i]] if i in fixed else range(6) for i in range(6)]))
out=Path(__file__).with_name('twelve_cert.json');out.write_text(json.dumps(blocks))
print(len(blocks),'witnesses cover',6**6,'tables')
