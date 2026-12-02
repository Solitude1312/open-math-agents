"""All-prime search for short consecutive product-one intervals."""
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
import sys


@lru_cache(maxsize=None)
def block(length, start):
    # Ascending coefficients of the shifted factorial minus one.
    p = [1]
    for j in range(start, start + length):
        p = [0] + p
        for i in range(len(p) - 1):
            p[i] += j * p[i + 1]
    p[0] -= 1
    return tuple(p)


def determinant(rows):
    rows = [row[:] for row in rows]
    sign, last = 1, 1
    for i in range(len(rows) - 1):
        if rows[i][i] == 0:
            pos = next((j for j in range(i + 1, len(rows)) if rows[j][i]), None)
            if pos is None:
                return 0
            rows[i], rows[pos] = rows[pos], rows[i]
            sign *= -1
        pivot = rows[i][i]
        for j in range(i + 1, len(rows)):
            for k in range(i + 1, len(rows)):
                top = pivot * rows[j][k] - rows[j][i] * rows[i][k]
                quotient, remainder = divmod(top, last)
                assert remainder == 0
                rows[j][k] = quotient
        last = pivot
    return sign * rows[-1][-1]


@lru_cache(maxsize=None)
def resultant(a, b, gap=0):
    # Multiplication by the longer polynomial modulo the shorter monic one.
    f, h = block(a, 0), block(b, a + gap)
    if len(f) > len(h):
        f, h = h, f
    d = len(f) - 1
    v = list(h)
    while len(v) > d:
        coeff = v.pop()
        for i in range(d):
            v[len(v) - d + i] -= coeff * f[i]
    rows = []
    for j in range(d):
        rows.append(v)
        coeff = v[-1]
        v = [x - coeff * s for x, s in zip([0] + v[:-1], f)]
    return abs(determinant(rows))


def triples(bound):
    for a in range(1, bound - 1):
        for b in range(1, bound - a):
            for c in range(1, bound - a - b + 1):
                yield a, b, c


def prime_divisors(n):
    ans = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            ans.append(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        ans.append(n)
    return ans


def candidate_primes(bound):
    candidates, ntriples = set(), 0
    for a, b, c in triples(bound):
        ntriples += 1
        d = gcd(resultant(a, b), resultant(b, c))
        d = gcd(d, resultant(a, c, b))
        assert d
        for p in prime_divisors(d):
            if p > a + b + c:
                candidates.add(p)
    return sorted(candidates), ntriples


def best_chain(p, span):
    # Factorials 0!,..., (p-1)! cover every chain after reduction modulo p.
    buckets = {}
    s = 1
    for n in range(p):
        if n:
            s = (s * n) % p
        buckets.setdefault(s, []).append(n)
    best = []
    for indexes in buckets.values():
        lo = 0
        for hi, n in enumerate(indexes):
            while n - indexes[lo] > span:
                lo += 1
            if hi + 1 - lo > len(best):
                best = indexes[lo:hi + 1]
    return best


if __name__ == "__main__":
    span, target = map(int, sys.argv[1:])
    assert target >= 3
    limit = span // (target // 3)
    ps, nt = candidate_primes(limit)
    print('span', span, 'target', target, 'triple span', limit, 'length triples', nt)
    print('candidate primes', ps, flush=True)
    best = []
    for p in ps:
        b = best_chain(p, span)
        if len(b) > target and (not best or len(b) - 1 >= best[0][0]):
            if best and len(b) - 1 > best[0][0]:
                best = []
            best.append((len(b) - 1, p, b))
    print('maximum witnesses meeting the target', best, flush=True)
