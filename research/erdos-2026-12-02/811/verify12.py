from itertools import product
from pathlib import Path
from collections import Counter
import json,math
q=12
blocks=json.loads(Path(__file__).with_name('twelve_cert.json').read_text())
powers=[6**i for i in range(6)]
seen=bytearray(6**6); maxclones=0;with_inf=0
for fixed,walk in blocks:
 fix=dict(fixed);assert len(walk)==6 and walk.count(12)<=1
 assert all(0<=v<=12 for v in walk)
 adj={}
 def put(x,y,v):
  pair=tuple(sorted((x,y)))
  assert adj.get(pair,v)==v
  adj[pair]=v
 for v in range(q):
  put(v,v,v%6);put(v,12,v%6)
 for dj,a in fixed:
  assert 0<=dj<6 and 0<=a<6
  for i in range(q):put(i,(i+dj+1)%q,(a+i)%6)
 assert {adj[tuple(sorted(pair))] for pair in zip(walk,walk[1:]+[walk[0]])}==set(range(6))
 maxclones=max(maxclones,max(Counter(walk).values()));with_inf+=(12 in walk)
 for word in product(*[[fix[i]] if i in fix else range(6) for i in range(6)]):
  seen[sum(v*w for v,w in zip(word,powers))]=1
assert all(seen)
print('verified',len(blocks),'blockers,',sum(seen),'tables;',maxclones,'clones suffice;',with_inf,'witnesses involve infinity')
