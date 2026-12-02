"""Exact first-stage test for a counterexample to Erdos-Gyarfas #617.

Retain q-s whole affine lines per nonvertical direction, allow all recolorings 
on unfixed edges, and require independence number at most s on the q*s
unfixed points of each color together with the extra vertex. Seek only 
colorings equivariant for (x,y)->(x+t,y+tx+t*t/2), with color shift +t.
"""
from itertools import combinations, product
from pathlib import Path
from functools import lru_cache
import argparse,json,math
from pysat.solvers import Solver

def rep(T,q):
    return min(tuple(sorted((a*a*t+b)%q for t in T)) for a in range(1,q) for b in range(q))

def investigate(q,T):
    s=len(T); half=pow(2,-1,q)
    ids={ (x,y):1+q*j+x for j,y in enumerate(T) for x in range(q)}
    # The unique point sent to infinity-neighbor in color 0 on each orbit.
    orbits=[[idx for (x,y),idx in ids.items() if (y-half*x*x)%q==c] for c in range(q)]
    # For feasibility of the *restricted model* at most one per orbit suffices.
    # If some orbit has no special point, its infinity edges may be colored
    # outside cores and provide no help. Do not force at least one.
    clauses=[[-i,-j] for a in orbits for i,j in combinations(a,2)]
    blocked={}
    for u,v in combinations(ids,2):
        x,y=u; xx,yy=v
        if y==yy or x==xx: continue
        slope=(yy-y)*pow((xx-x)%q,-1,q)%q
        # The line becomes horizontal under the inverse shear by slope.
        if (y-slope*x+half*slope*slope)%q not in T:
            blocked.setdefault(u,set()).add(v);blocked.setdefault(v,set()).add(u)
    # Cliques in the graph of permanently nonzero-colored edges which use one
    # point from each horizontal strip give forced clauses on infinity edges.
    def ext(prefix,domains):
        if not domains:
            yield [ids[v] for v in prefix];return
        i=min(range(len(domains)),key=lambda j:len(domains[j]))
        for v in domains[i]:
            rest=[d & blocked.get(v,set()) for j,d in enumerate(domains) if i!=j]
            if all(rest):yield from ext(prefix+(v,),rest)
    groups=[{(x,y) for x in range(q)} for y in T]
    forced=list(ext((),groups))
    clauses.extend(forced)
    with Solver(name='cadical195',bootstrap_with=clauses) as solver:
        sat=solver.solve()
        w=[u for u,i in ids.items() if i in solver.get_model()] if sat else []
    return dict(q=q,strip=T,forced=len(forced),sat=sat,selected=w,orbitSizes=list(map(len,orbits)))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('q',type=int);p.add_argument('s',type=int);args=p.parse_args()
    q=args.q;s=args.s
    assert q%2 and all(q%i for i in range(2,math.isqrt(q)+1))
    allsets={rep(T,q) for T in combinations(range(q),s) if 0 in T}
    results=[]
    for T in sorted(allsets):
        row=investigate(q,T);results.append(row)
        print(q,T,row['forced'],row['sat'],flush=True)
    Path(__file__).with_name(f'first-{q}-{s}.json').write_text(json.dumps(results))
