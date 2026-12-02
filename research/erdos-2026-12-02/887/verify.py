"""Finite checks for parts of the octic argument. Standard library only."""
from collections import Counter
from itertools import combinations, product
from math import prod


def check_partitions():
    rows = [(1,) + tuple(1 if j in plus else -1 for j in range(1,8))
            for plus in combinations(range(1,8),3)]
    counts = Counter()
    for chosen in combinations(rows,4):
        if any(sum(a*b for a,b in zip(u,v)) != 0 for u,v in combinations(chosen,2)):
            continue
        triples = list(combinations(chosen,3))
        for a,b,c in triples:
            parities = [x*y*z for x,y,z in zip(a,b,c)]
            patterns = Counter(zip(a,b,c))
            assert sorted(patterns.values()) in ([1]*8,[2]*4)
            if len(set(parities)) == 1:
                last = next(row for row in chosen if row not in (a,b,c))
                assert all(sum(t for x,y,t in zip(a,b,last) if (x,y)==s) == 0
                           for s in product((-1,1),repeat=2))
                counts['two equal-sum roots per cell'] += 1
                break
        else:
            a,b,c,last = chosen
            assert len({x*y*z*t for x,y,z,t in zip(a,b,c,last)}) == 1
            counts['fourth sign is the product'] += 1
    print("Four-partition types:", dict(counts))


def check_lower():
    offsets = [1,2,4,7]
    t,z = 1,22
    for step in range(1,16):
        t,z = z+15*t,15*z+224*t
        assert z*z-224*t*t==260
        factors = [t*t-a*a for a in offsets]
        n = prod(factors)
        pairs = [(factors[0]*factors[i],
                  prod(factors[j] for j in (1,2,3) if j!=i)) for i in (1,2,3)]
        signed = [1,2,4,-7]
        pairs.append((prod(t+a for a in signed),prod(t-a for a in signed)))
        mid = t**4-35*t*t+56
        pairs.append((mid+t*z,mid-t*z))
        assert all(a*b==n and a>0 and b>0 and a!=b for a,b in pairs)
        M = 2*t**4-70*t*t
        assert sorted(a+b-M for a,b in pairs)==[-112,112,113,212,788]
        for a,b in pairs:
            d=max(a,b)
            # u=d-n/d; t0=d+n/d. Exact elimination of radicals in
            # d < sqrt(n)+31*n^(1/4), from (d-sqrt(n))^2 < 31^2 sqrt(n).
            assert (d*d+n)**2 < n*(2*d+31**2)**2
    print("Known five-divisor Pell example checked at 15 integral parameters.")


if __name__ == '__main__':
    check_partitions()
    check_lower()
