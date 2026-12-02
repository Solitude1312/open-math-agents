"""Exact examples of dense induced subgraphs in Bradac's ordered incident-flag host."""
from itertools import combinations
from math import gcd

def dot(v,f,q): return sum(a*b for a,b in zip(v,f))%q

def test(t,q):
    # 2t distinct flags in projective t-space. Use a prime field Fq with q>t.
    assert q>t and all(q%i for i in range(2,int(q**.5)+1))
    n=t+1
    e=lambda j:tuple(int(i==j) for i in range(n))
    # old point e_i, old functional is the indicator of coordinates j>i.
    old=[(e(i),tuple(int(j>i) for j in range(n))) for i in range(t)]
    # new point e_t + sum_{j<i} e_j, functional e_i^*.
    new=[(tuple(int(j==t or j<i) for j in range(n)),e(i)) for i in range(t)]
    flags=old+new
    # These coordinates are normalized 0/1 representatives. A single exception:
    # f_{t-1}=e_t and the new functionals stop at e_{t-1}, so still distinct.
    assert all(dot(v,f,q)==0 for v,f in flags)
    assert all(len(set(s))==2*t for s in zip(*flags))
    missing=[]
    for i,j in combinations(range(2*t),2):
        v,f=flags[i]; w,g=flags[j]
        if dot(v,g,q)!=0 or dot(w,f,q)==0:missing.append((i,j))
    assert missing==[(i,i+t) for i in range(t)]
    for p in range(t,2*t+1):
        assert sum(j<p for i,j in missing)==p-t
    return missing
for t in range(2,17):
    test(t,19)
print('checked dimensions 2 through 16 over F19; the missing pairs match exactly')
