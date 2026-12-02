# High-height search for Erdős 677

Internal notes, December 2, 2026. No equal-length collision was found in this search. Arbitrarily large lengths and heights remain open.

Let n+1,...,n+k be the earlier interval and m+1,...,m+k the later, with m >= n+k. The multiplicative defect of an interval is the product of its entries divided by their LCM. At a prime p the defect valuation is the sum over powers h=p^j < k of max(number of interval multiples of h minus 1, 0). The smaller powers divide the largest such power. Thus all possible defect ratios can be enumerated by combining the per-prime valuation differences from residues modulo their own largest power. A collision forces a ratio R>1, since the later product is strictly larger. All such ratios are covered even if some combinations would violate other conditions.

Put X=2n+k+1 and Y=2m+k+1. Define Q(z) as the product of z+r for r=1−k,3−k,…,k−1. Then Q(Y)/Q(X)=R and Y−X≥2k. Let α=R^(1/k). Write g(z)=Q(z)/z^k. For z>k−1, g(z) is the product over positive shifts r of (1−r²/z²), so g increases and 1<Y/X<α.

For X≥2k, the difference log g(Y)−log g(X) is bounded above by (4/3)(1−X²/Y²) times the sum of r²/X². This follows from the mean value theorem on log(1−t) for 0≤t≤1/4. The sum of the positive r² is k(k²−1)/6. Using 1−exp(−u)≤u and Y/X≤α gives

    0 < α − Y/X ≤ (2/9)(k²−1)(α−1/α)/X².

At smaller X one can enumerate directly, since the defect ratio is at most (k−1)! by the standard product/LCM divisor bound (also follows by comparing each valuation with that of (k−1)!), and α<k. The script tests a superset of that range.

With X bounded by L, the script rounds α down to a rational target t with error at most 1/[10^6(L+1)²]. This uses an integer kth root on a scaled radicand, so none of the enumeration or comparisons use floating point. If u/v is Y/X in lowest terms, it is among rationals satisfying |t−u/v|<C/v² with an integer C determined from the last bound and an upper rational enclosure of α.

For convergents P/Q with successor P'/Q', write (u,v)=a(P,Q)+b(P₀,Q₀) in the basis of consecutive convergents. Their determinant has absolute value one. When Q≤v≤Q'/2, |b|=|uQ−vP|<C Q/v+v/Q'≤C Q/v+1/2. If b=0 the candidate is the convergent itself. Otherwise v≤2C Q/(2|b|−1). If Q'/2≤v<Q', use P'/Q' instead. Then |b|<2C+1, and v is in [Q'/2,Q']. These bounds give the finite enumeration in lcm_approximants.py. At the last convergent of a rational target its error vanishes, and the same first branch applies without the term v/Q'.

For a candidate u/v>1 below α, Q(hu)/Q(hv) decreases strictly to (u/v)^k with integral scale h and hv≥2k. This holds factor by factor, since (1−r²/(hu)²)/(1−r²/(hv)²)>1 decreases with h. The scan brackets a possible root by doubling h and locates it by integer binary search, subject to h(u−v)≥2k. It verifies the original two LCMs at any candidate equality with the prescribed parity.

The completed scans used X≤10^40 at lengths 3–12, and X≤10^32 at lengths 13–16. None produced a collision. Development checks compared the rational-approximation routine with naive denominator enumeration for 200 reproducible rational targets, and recovered all 100 planted product-ratio identities generated from random disjoint intervals. The latter synthetic ratios were intentionally unrestricted so that positive examples existed. This method gives height bounds only. It does not bound the location of the final collision for any length.

Independent replay: verify_lcm_farey.py computed all of the same lengths and height bounds using exact bounding intervals and the Farey successor recurrence. It divided reduced denominators into dyadic ranges, computed the defect factors directly from integer products and LCMs, and searched exact scaling polynomials. An even-length scale g necessarily satisfies g² | (A−B)Q(0), where R=A/B is reduced, since Q(z) is even. Both runs returned zero collisions. A separate brute enumeration checked the endpoints, denominators and completeness of 300 rational Farey windows. The two candidate counts need not agree because the enclosing intervals differ.

Reproduction from this folder:

    python verify_lcm_farey.py 40 3 4 5 6 7 8 9 10 11 12
    python verify_lcm_farey.py 32 13 14 15 16

There is also an unbounded necessary condition. Let d=m−n, and suppose M is common to both intervals. Each maximal prime power dividing M divides a member of both intervals, hence divides one of d−k+1,…,d+k−1. Thus M divides the LCM of this difference interval. At a transported divisor v | (n+i,m+j), let F(t)=∏(t+h) for h=1,…,k, D_t=F(t)/M for t=m,n, and U_i=(−1)^(i−1)(i−1)!(k−i)!. Taylor expansion with integer coefficients in F(m)D_n=F(n)D_m gives

    v² | D_n U_j (m+j) − D_m U_i (n+i).

If k>1 and j=i or j=k+1−i, then |U_i|=|U_j|. A zero right side would force F(m)/(m+j)=F(n)/(n+i), impossible since every factor in the later block is larger than every factor in the earlier block. This does not exclude all other positions. Related public work, including restrictions from prime-power transport, is listed at https://www.erdosproblems.com/forum/thread/677 . No novelty claim for these restrictions.
