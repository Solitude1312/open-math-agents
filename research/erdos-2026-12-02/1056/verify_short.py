"""Replay the bounded-span result by rational Euclidean resultants."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod


@lru_cache(maxsize=None)
def poly(start, n):
    # Descending coefficients, recursively multiply by the final linear term.
    coeffs = (1,)
    for a in range(start, start+n):
        coeffs = tuple(x+a*y for x,y in zip(coeffs+(0,), (0,)+coeffs))
    return coeffs[:-1]+(coeffs[-1]-1,)


def res(p, q):
    d, e = len(p)-1, len(q)-1
    if e == 0:
        return abs(q[0])**d
    if d < e:
        return res(q,p)
    r = list(p)
    while len(r) >= len(q):
        v = Fraction(r[0],q[0])
        for j,c in enumerate(q):
            r[j] -= v*c
        while r and r[0]==0:
            r.pop(0)
    if not r:
        return 0
    denominator = lcm(*(x.denominator for x in r))
    scaled = [int(x*denominator) for x in r]
    content = gcd(*scaled)
    primitive = tuple(x//content for x in scaled)
    value = (abs(q[0])**(d-len(r)+1) * Fraction(content,denominator)**e
             * res(q,primitive))
    assert value.denominator==1
    return int(value)


@lru_cache(maxsize=None)
def pair(a,b,gap):
    return res(poly(0,a),poly(a+gap,b))


def divisors(n):
    d=2
    while d*d<=n:
        if n%d==0:
            yield d
            while n%d==0:
                n//=d
        d+=1
    if n>1:
        yield n


def replay():
    candidates=set()
    for end in range(3,51):
        for u,v in combinations(range(1,end),2):
            a,b,c=u,v-u,end-v
            common=gcd(pair(a,b,0),pair(b,c,0))
            if common>end:
                common=gcd(common,pair(a,c,b))
                candidates.update(p for p in divisors(common) if p>end)
    hits=[]
    for p in sorted(candidates):
        # Direct modular products: each start enumerates returns to 1.
        for start in range(1,p):
            val=1
            ends=[]
            for last in range(start,min(start+100,p)):
                val=val*last%p
                if val==1:
                    ends.append(last)
            if len(ends)>=6:
                hits.append((p,start,ends))
    assert hits==[(71,8,[9,19,51,61,63,70])]
    print('candidate primes:', sorted(candidates))
    print('all hits with at least six intervals and span <= 100:', hits)
    print('shortest six-interval span:', 70-8+1)


if __name__=='__main__':
    replay()
