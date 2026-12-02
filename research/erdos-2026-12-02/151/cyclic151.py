"""Enumerate cyclic distance graphs of order n and check the clique-transversal dual."""
import itertools as it, math, json
from pathlib import Path

def independent(n, adj, target):
    def extend(mask, left):
        if left == 0: return ()
        while mask.bit_count() >= left:
            b=mask & -mask
            mask ^= b
            v=b.bit_length()-1
            tail=extend(mask & ~adj[v], left-1)
            if tail is not None: return (v,)+tail
        return None
    return extend((1<<n)-1,target)

def maximal(n,adj):
    def visit(chosen,cand,prev):
        if cand==prev==0 and len(chosen)>=2:
            yield sum(1<<v for v in chosen)
        while cand:
            b=cand&-cand;v=b.bit_length()-1
            yield from visit(chosen+[v],cand&adj[v],prev&adj[v])
            cand ^= b;prev |= b
    return list(visit([], (1<<n)-1, 0))

def clique_avoider(n,cliques,k):
    ending=[[] for _ in range(n)]
    for c in cliques: ending[c.bit_length()-1].append(c)
    def extend(mask,lo,left):
        if left==0:return tuple(v for v in range(n) if mask>>v&1)
        for v in range(lo,n-left+1):
            m=mask|(1<<v)
            if all(m&c!=c for c in ending[v]):
                got=extend(m,v+1,left-1)
                if got is not None:return got
        return None
    # Translation symmetry sends any nonempty feasible set to one containing 0.
    return extend(1,1,k-1)

def audit(n,ds,w):
    def edge(i,j):
        return min((i-j)%n,(j-i)%n) in ds and i!=j
    for k in range(2,len(w)+1):
        for c in it.combinations(w,k):
            if all(edge(i,j) for i,j in it.combinations(c,2)):
                if not any(all(edge(i,x) for i in c) for x in range(n)):
                    raise AssertionError((n,ds,w,c))

def main(n,t):
    all_ds=range(1,n//2+1)
    reps={}
    units=[a for a in range(1,n) if math.gcd(a,n)==1]
    cnt=0
    for k in range(t//2+1):
        for ds in it.combinations(all_ds,k):
            if 2*k-int(n%2==0 and n//2 in ds)>=t: continue
            cnt+=1
            rep=min(tuple(sorted(min(d*a%n,-d*a%n) for d in ds)) for a in units)
            reps[rep]=reps.get(rep,0)+1
    data=[]
    for ds in reps:
        adj=[sum(1<<j for j in range(n) if min((j-i)%n,(i-j)%n) in ds) for i in range(n)]
        w=independent(n,adj,t)
        how='independent'
        if w is None:
            w=clique_avoider(n,maximal(n,adj),t)
            how='clique-free'
        if w is None: raise ValueError(('candidate',n,t,ds))
        audit(n,ds,w)
        data.append((ds, list(w),how,reps[ds]))
    Path(__file__).with_name(f'cyclic151-{n}-{t}.json').write_text(json.dumps(data))
    print(n,t,'sparse distance lists',cnt,'unit orbits',len(data),'needed maximal cliques test',sum(x[2]!='independent' for x in data),flush=True)
if __name__=='__main__':
    for n,t in [(40,10),(41,10),(42,10),(43,10),(44,10),(45,10),(46,10)]: main(n,t)
