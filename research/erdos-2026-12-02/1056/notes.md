# Adjacent product-one intervals for Erdős 1056

The target is existence for every k, allowing both the prime and the lengths to depend on k. For the original formulation see https://www.erdosproblems.com/1056 and the site's target https://lefttosolve.com/p/Erdos1056.erdos_1056 . The calculations here use the usual positive nonempty intervals, whose products are 1 modulo p. They do not establish the target.

## Fixed interval lengths constrain the prime

With first term x, write F[a,t](X) = product over 0 ≤ i < a of (X+t+i), minus 1. Two intervals of lengths a,b starting at x and x+a+g have modular product 1 only if p divides

    R(a,b,g) = |Res(F[a,0], F[b,a+g])|.

This follows by reducing the resultant modulo p: the two polynomials have the common root x. For nonnegative g, this resultant is always a positive integer. In fact any product of distinct integral linear factors minus one is irreducible over Q. If it factored into nonconstant monic polynomials U,V in Z[X], evaluating at each root of the original product would give U·V=−1 there, hence U+V=0 there. The degree of U+V is less than the number of those roots, yet its leading coefficient is positive. Gauss's lemma justifies working with monic integer factors. The disjoint shifts give different monic irreducible polynomials (for equal degrees compare coefficients of the next-highest power, or directly compare the two linear polynomials in degree one). Hence their resultant is nonzero. In particular a fixed pair of consecutive lengths cannot be extended to unbounded chain length by varying only p and the starting position: there are finitely many possible primes and a chain at p has total length at most p−1.

There is also an obstruction for almost all primes. Any complex root z of F[a,0] satisfies |z+i| ≤ 1 for at least one 0 ≤ i < a, since the product of the absolute values is 1. Consequently for a,b ≤ H and g=0 each root has |F[b,a](z)| ≤ (2H+1)^b+1. The product-of-root-values formula gives log R(a,b,0) = O(H² log(2H)). Summing over a,b≤H gives O(H⁴ log(2H)). In [X,2X] each exceptional prime admitting two adjacent blocks of lengths ≤H contributes at least log X to that sum. Taking H=floor(X^(1/4)/(log X)^(1/4+η)) for any fixed η>0, the proportion of such primes among primes in [X,2X] tends to zero, by the prime number theorem. Exceptional primes and long intervals are allowed in the original question.

## Exact search under a bound on the total span, with no prime cutoff

If there are at least six blocks totaling at most 100 terms, one of the first two groups of three has total length at most 50. For that triple of lengths a,b,c, its prime exceeds a+b+c because the chain never reaches a multiple of p. The prime must divide all of R(a,b,0), R(b,c,0), R(a,c,b). The middle resultant uses a translation of the variable. Testing prime divisors of the three-way gcd for all C(50,3)=19600 triples leaves these 26 candidates:

    17 23 29 31 43 53 59 61 67 71 83 89 97 109 127 139 199 227 271 281 311 347 349 359 709 1187

Every chain translates modulo p to a subinterval of 1,...,p−1. If its first term is u, its possible right endpoints v are precisely the indices for which v! ≡ (u−1)! modulo p. The only result with six or more intervals is the following one, up to translation by a multiple of 71:

    p = 71
    factorial indices: 7, 9, 19, 51, 61, 63, 70
    factorial residue: 70
    intervals: [8,9], [10,19], [20,51], [52,61], [62,63], [64,70].

Thus the shortest possible six-block span is 63, and seven blocks need more than 100 terms. The witness at 71 is compatible with the historical factorial-collision tables; no claim of priority for the witness itself is made.

Two independent ordinary Python programs reproduce the classification. The first forms a multiplication matrix in a monic polynomial quotient, uses a fraction-free determinant, and scans sliding windows of repeated factorial residues. The second uses the rational polynomial division formula for resultants, strips polynomial content between divisions, and checks the modular product from every possible starting point. All prime factors of the candidate gcds are obtained by trial division, including the final factor after the square-root stopping test.

    python short_chains.py 100 6
    python verify_short.py
