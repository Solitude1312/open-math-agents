# Exact digit tilings and Erdős problem 1192

For a subset S of a finite abelian group, write E_r(S) for the number of ordered 2r-tuples in S in which the sums of the first and last r entries coincide. The bounds below concern a possible construction for the open problem. They do not settle the general question.

## Balanced prime-power factorizations

Let p be a prime, r≥2, d≥1, N=p^(rd), Q=p^d. Assume every element of Z/N has exactly one representation as a sum of one element from each of S_1,…,S_r, with |S_i|=Q. Then

    sum_i E_r(S_i) / Q^r ≥ (p−1) rd(r−1) / sqrt(p).

Indeed, write A_i(X)=sum_{s in S_i} X^s using representatives in [0,N). The product of these masks vanishes at every nontrivial N-th root. Each Φ_{p^j}, for 1≤j≤rd, divides at least one mask over the integers. Since Φ_{p^j}(1)=p, at most d distinct factors of this form can divide any one mask. Thus every bit level k=j−1 is assigned to exactly one color, and each color gets exactly d levels.

At a level assigned to color i, reduce A_i modulo X^(p^(k+1))−1. Its coefficients are residue counts. Since the reduced polynomial is divisible by 1+X^(p^k)+⋯+X^((p−1)p^k) and has degree below p^(k+1), all p children of a given residue modulo p^k have equal counts. Every occupied cell therefore branches at every assigned level. Exactly p^d leaves are available. This forbids branching at any other level, and every occupied depth-k cell contains Q/p^b elements, where b=b_i(k) counts the assigned levels strictly below k.

Use unnormalized Fourier coefficients. Orthogonality gives

    sum_{ord χ | p^k} |hat S_i(χ)|² = p^k Q² / p^b.

On a level k not assigned to i, subtract the expression at k from that at k+1. The (p−1)p^k characters of order exactly p^(k+1) have mean squared coefficient Q²/p^b. Jensen's inequality on that shell, then finite Plancherel for the r-fold convolution, give

    E_r(S_i)/Q^r ≥ (p−1) sum_{k not assigned to i} p^(k−r b_i(k)).

At each level k the r exponents sum to zero. The sum of the exponents on the assigned pairs is rd(rd−1)/2 − r²d(d−1)/2 = rd(r−1)/2. The remaining rd(r−1) exponents therefore average −1/2. AM–GM gives the claimed bound.

If such tiles are combined by taking their union as an r-basis, the union has at least the energy of the worst tile. Thus exact balanced tilings are incompatible with a uniform critical-scale energy bound on arbitrarily large cyclic prime powers.

## Nonuniform triangular digit constructions

For a mixed-radix cyclic interval of length N, suppose each radix q≥2 is assigned to a single color. Each set branches into every child at its assigned levels and exactly one otherwise. Assume equal final sizes Q=N^(1/r). The same shell calculation applies to the subgroup of characters whose order divides the current prefix modulus D. If B_i is the number of occupied prefix cells of color i and w_i=D/B_i^r, then the next radix contributes at least (q−1)w_i to the normalized energy of each nonbranching color. This is exactly the increase in its w_i, while w_i decreases for the branching color.

Let K=sum_i E_r(S_i)/Q^r. Since all w_i start at 1, each w_i is at most 1+K throughout the process. At every step their product is 1, so all are at least (1+K)^(-(r−1)). Consequently

    K ≥ (r−1)(1+K)^(-(r−1)) sum_stages(q−1)
      ≥ (r−1)(1+K)^(-(r−1)) log N.

For this argument the triangular branching property is assumed. The prime-power case above derives it from exact factorization.
