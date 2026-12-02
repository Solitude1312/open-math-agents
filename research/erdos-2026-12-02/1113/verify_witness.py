"""Independent replay of the fixed coefficient and primality certificates."""
from math import gcd, prod
import json
from pathlib import Path


def mod_power(a, b, m):
    result = 1
    while b:
        if b & 1:
            result = result*a % m
        a = a*a % m
        b //= 2
    return result


def prove_prime(n, factors, witnesses):
    """Apply Pocklington to the fully factored divisor F of n-1."""
    F = prod(p**e for p,e in factors.items())
    assert F*F > n and (n-1) % F == 0
    for p in factors:
        a = witnesses[str(p)]
        assert mod_power(a,n-1,n) == 1
        assert gcd(mod_power(a,(n-1)//p,n)-1,n) == 1


def main():
    cert = json.loads(Path(__file__).with_name('witness.json').read_text())
    q,x,m = (cert[k] for k in ('q','x','m'))
    assert q > 10**44 and x == 5*q and m == x**4
    prove_prime(q,{2:96},cert['q_witness'])
    minus,plus = cert['factors']
    assert minus == 2*x*x-2*x+1 and plus == 2*x*x+2*x+1
    assert minus*plus == 4*m+1
    for p,w in zip((minus,plus),cert['p_witnesses']):
        prove_prime(p,{2:1,5:1,q:1},w)
        assert mod_power(16,(p-1)//q,p) != 1
    small = (3,17,97,241,257,673)
    assert x % (10*prod(small)) == 44745755
    for p in small:
        assert mod_power(2,48,p) == 1 and p < m+1
    for n in range(48):
        matches = [p for p in small if (m*mod_power(2,n,p)+1)%p == 0]
        assert bool(matches) == (n%4 != 2)
    print('PASS: q and both complete factors of 4m+1 are prime.')
    print('PASS: both orders of 16 are divisible by q.')
    print('PASS: all 48 residue cases in the Sierpinski proof.')
    print('q =', q)


if __name__ == '__main__':
    main()
