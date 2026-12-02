"""Directly restrict the published recursive extension to a finite value set.

This independently checks the relative positions, without importing four_ap,
computing enormous ranks, generating SAT clauses or trusting a SAT solver.
"""
from itertools import combinations
from pathlib import Path
import json

def suffix(prefix, stop, extras, wanted):
    # Target is [0,stop) union extras. Return the largest appended integer
    # (-1 for none) and the appended word restricted to wanted.
    if max(prefix, default=-1) <= 0:
        used = set(prefix)
        top = max([-1, *(n for n in extras if n not in used),
                   next((k for k in (stop-1,stop-2) if k>=0 and k not in used),-1)])
        found = [v for v in wanted if v not in used and (v < stop or v in extras)]
        width = max((v.bit_length() for v in found),default=0)
        def key(v):
            return tuple((v>>i)&1 for i in range(width))
        return top, sorted(found, key=key)
    parts = [[v//2 for v in prefix if v%2==bit] for bit in range(2)]
    add = [{v//2 for v in extras if v%2==bit} for bit in range(2)]
    wanted_parts = [{v//2 for v in wanted if v%2==bit} for bit in range(2)]
    even, e = suffix(parts[0], (stop+1)//2, add[0], wanted_parts[0])
    odd, o = suffix(parts[1], max(stop//2,2*even), add[1], wanted_parts[1])
    return max(2*even,2*odd+1), [2*v+1 for v in o]+[2*v for v in e]

def stage17(wanted):
    prefix = []
    for target in range(16):
        top,_ = suffix(prefix,0,{target},set())
        assert top < 3000
        _,all_new = suffix(prefix,0,{target},set(range(top+1)))
        prefix += all_new
    assert len(prefix)==354 and len(set(prefix))==354
    _, new = suffix(prefix,0,{16},wanted)
    return [v for v in prefix if v in wanted] + new

if __name__ == "__main__":
    here=Path(__file__).resolve().parent
    for name in ("color197.json","color197positive.json"):
        data=json.loads((here / name).read_text())
        word=data["vertices"]
        assert data["stage"]==17
        assert stage17(set(word))==word
        assert len(word)==len(set(word))
        assert sum(a+c==2*b for a,b,c in combinations(word,3))==data["edges"]
        assert all(a+c!=2*b or b+d!=2*c for a,b,c,d in combinations(word,4))
        print(name, len(word),data["edges"],"confirmed")
