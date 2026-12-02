"""Exact arithmetic checks accompanying the five-prime calculation."""
from math import isqrt, prod


def is_prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def digits(n, base):
    result = []
    while n:
        n, r = divmod(n, base)
        result.append(r)
    return result


def omitted_by_lucas(n, k, p):
    ds = digits(n, p)
    return all(j < len(ds) and v <= ds[j] for j, v in enumerate(digits(k, p)))


def factorial_val(n, p):
    ans = 0
    while n:
        n //= p
        ans += n
    return ans


def cofactor_coeffs(offset, offsets):
    poly = [1]
    for other in offsets:
        if other != offset:
            a = other - offset
            poly = [x + a*y for x,y in zip([0]+poly, poly+[0])]
    return poly


def example():
    offsets = (0,2,6,18,66)
    t = 100116221
    primes = [t+a for a in offsets]
    assert all(is_prime(p) for p in primes)
    negative = [{j for j,c in enumerate(cofactor_coeffs(a,offsets)) if c < 0}
                for a in offsets]
    assert negative == [set(),{0},{1},{0,2},{1,3}]
    n = prod(primes)
    x,y = primes[2],primes[4]
    h = y-x
    k = x*y*((x+h-1)//h)
    assert 1 < k <= n//2
    omitted = []
    for p in primes:
        v = factorial_val(n,p) - factorial_val(k,p) - factorial_val(n-k,p)
        assert omitted_by_lucas(n,k,p) == (v==0)
        if v==0:
            omitted.append(p)
    assert omitted == [x,y]
    print('t =',t,'prime factors =',primes)
    print('n =',n,'k =',k,'gcd at this column =',n//(x*y))
    print('negative coefficient positions =',negative)


if __name__ == '__main__':
    example()
