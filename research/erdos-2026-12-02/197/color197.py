"""Extract an induced non-two-colourable subsequence of Ho's canonical order."""
from pathlib import Path
import itertools
import json
import random
import sys

from pysat.solvers import Solver

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root / "ho"))
from four_ap import Permutation

p = Permutation()
p.value(2047)
zero_free = "--positive" in sys.argv
rank = {a: pos for a in (range(1,512) if zero_free else range(256))
        if (pos := p._word.position(a)) is not None}
guard = max(rank) + 2
assert all(p._word.value(pos) == a for a, pos in rank.items())
edges = [(a,b,c) for b in rank for a in rank if a < b and (c := 2*b-a) in rank
         and min(rank[a],rank[c]) < rank[b] < max(rank[a],rank[c])]

def core(candidate, seed):
    rng = random.Random(seed)
    with Solver(name="g4") as s:
        for a,b,c in edges:
            if all(t in candidate for t in (a,b,c)):
                guards = [-guard-t for t in (a,b,c)]
                s.add_clause([1+a,1+b,1+c] + guards)
                s.add_clause([-1-a,-1-b,-1-c] + guards)
        def check(vertices):
            if s.solve(assumptions=[guard+t for t in vertices]):
                return None
            return {t-guard for t in s.get_core()}
        vertices = list(candidate)
        rng.shuffle(vertices)
        active = check(vertices)
        if active is None:
            return None
        for v in vertices:
            if v in active:
                new = check(active - {v})
                if new is not None:
                    active = new
        return active

def independent_check(word):
    # Rebuild all hyperedges from chronological order, without the rank map.
    triples = [e for e in itertools.combinations(range(len(word)),3)
               if word[e[0]] + word[e[2]] == 2*word[e[1]]]
    nodes = 0
    def visit(colors):
        nonlocal nodes
        nodes += 1
        while True:
            weights = [0] * len(word)
            forced = False
            for e in triples:
                known = {colors[i] for i in e if i in colors}
                if len(known) == 2:
                    continue
                unknown = [i for i in e if i not in colors]
                if not unknown:
                    return False
                if len(unknown) == 1:
                    colors[unknown[0]] = 1-known.pop()
                    forced = True
                    break
                for i in unknown:
                    weights[i] += 4-len(unknown)
            if not forced:
                if not max(weights):
                    return True
                v = max(range(len(word)), key=weights.__getitem__)
                return any(visit(dict(colors) | {v:bit}) for bit in (0,1))
    assert not visit({0:0})
    return len(triples), nodes

if __name__ == "__main__":
    best = set(rank)
    for k in range(220):
        if k % 3 and k:
            candidate = best | {v for v in rank if random.Random(999*k+v).random()<0.42}
        else:
            candidate = set(rank)
        found = core(candidate,k)
        if found and len(found) < len(best):
            best = found
            word = sorted(best,key=rank.get)
            counts = independent_check(word)
            data = dict(stage=p._next_target, vertices=word, edges=counts[0], searchNodes=counts[1])
            name = "color197positive.json" if zero_free else "color197.json"
            (root / name).write_text(json.dumps(data) + "\n")
            print(data,flush=True)
