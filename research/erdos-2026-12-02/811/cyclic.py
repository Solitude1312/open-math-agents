"""Check cyclic-color-shift one-point blow-up templates for rainbow C6."""
import argparse,itertools
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool

def test(q, solver_name='cadical195', balanced=True):
 assert q%12==0
 pool=IDPool()
 vs=[[pool.id((d,a)) for a in range(6)] for d in range(1,q//2+1)]
 def variable(i,j,c):
  if i==q:i,j=j,i
  if i==j or j==q:return c==i%6
  d=(j-i)%q
  if d>q//2:i,j=j,i;d=q-d
  return vs[d-1][(c-i)%6]
 cn=[]
 for row in vs:
  cn.append(row)
  cn.extend([-a,-b] for a,b in itertools.combinations(row,2))
 if balanced:
  for c in range(6):
   items=[variable(0,j,c) for j in range(1,q)]
   cn+=CardEnc.atmost(items,q//6-int(c==0),vpool=pool,encoding=EncType.seqcounter).clauses
 # Search for violations with an ordinary type 0: every rainbow cycle contains
 # an ordinary type; translating types rotates colors and can send that type to 0.
 def cuts(vals):
  def ecol(i,j):
   if i==q:return j%6
   if j==q or i==j:return i%6
   d=(j-i)%q
   if d>q//2:i=j;d=q-d
   return (vals[d-1]+i)%6
  found=set()
  for b in range(q+1):
   groups={}
   for u,v in itertools.product(range(q+1),repeat=2):
    path=(0,u,v,b)
    if path.count(q)>1:continue
    edges=list(zip(path,path[1:]))
    cols=[ecol(i,j) for i,j in edges]
    if len(set(cols))!=3:continue
    bit=sum(1<<c for c in cols)
    ids=tuple(sorted({k for (i,j),c in zip(edges,cols) if type(k:=variable(i,j,c))==int}))
    groups.setdefault((bit,q in (u,v)),set()).add(ids)
   for (m,inf),left in groups.items():
    if m>=63-m:continue
    for other in ([False] if inf else [False,True]):
     for ll in left:
      for rr in groups.get((63-m,other),()):
       found.add(tuple(sorted({-i for i in ll+rr})))
   if len(found)>12000:break
  return found
 steps=0;total=0
 with Solver(name=solver_name,bootstrap_with=cn) as sol:
  while True:
   sol.conf_budget(300000);ok=sol.solve_limited()
   if ok is not True:
    print(q,solver_name,'balance',balanced,'status',ok,'queries',steps,'cuts',total,flush=True);return
   chosen=set(sol.get_model())
   vals=[next(i for i,v in enumerate(row) if v in chosen) for row in vs]
   cc=cuts(vals);steps+=1
   if not cc:
    print('FOUND',q,balanced,vals,flush=True);return
   for c in sorted(cc,key=lambda z:(len(z),z))[:5000]:
    sol.add_clause(list(c));total+=1
   if steps>=200:
    print('unknown, round cap',q,total,flush=True);return
if __name__=='__main__':
 arg=argparse.ArgumentParser()
 arg.add_argument('q',type=int,nargs='+');arg.add_argument('--unrestricted',action='store_true')
 arg.add_argument('--solver',default='cadical195')
 a=arg.parse_args()
 for q in a.q:test(q,a.solver,not a.unrestricted)
