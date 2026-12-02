# A five-prime family for the Erdős–Szekeres binomial gcd

For composite n put f(n)=min gcd(n,binom(n,k)), where 1<k≤n/2. Problem 700(a) asks which n attain the general upper bound n/P(n). The largest prime and largest prime-power formulations agree on squarefree n. The calculation below gives the exact minimum on one infinite squarefree family, and an eventual classification algorithm for every fixed cluster shape. It does not decide the general classification.

## Local theorem

Fix distinct integer offsets a₁<…<a₅. Write pᵢ=T+aᵢ. For each i expand

    Fᵢ(Y) = ∏_{j≠i}(Y+aⱼ−aᵢ).

Assume every coefficient is nonzero, and that the negative coefficient positions, counted from the constant term at position zero, are respectively

    ∅, {0}, {1}, {0,2}, {1,3}.

For all sufficiently large T at which all five pᵢ are prime, if N=p₁p₂p₃p₄p₅, then **f(N)=p₁p₂p₄**. The prime factors omitted at a minimizing column are p₃ and p₅.

A sufficient condition on the offsets is that at each interior offset the smallest gap to an offset on its right exceeds 16 times the largest gap to its left. In each elementary symmetric coefficient of Fᵢ a term of maximal absolute value uses as many positive differences as possible. Every term using fewer positive differences is at most 1/16 of this maximal magnitude: replace one selected negative difference by an unused positive difference and then bound by the maximal product. The maximal-positive-count terms have identical sign, and a coefficient has at most six terms. Thus its sign is (−1)^max(0,i−1−j) at degree j, as asserted. The explicit shape (0,2,6,18,66) also satisfies the sign criterion directly.

### Rigidity for two omitted primes

Say a prime p dividing N is omitted if p does not divide binom(N,k). Lucas's theorem says that every base-p digit of k is bounded by the corresponding digit of N. In particular p divides k, and adding k and N−k in base p has no carries.

For any polynomial U with fixed integer coefficients, normalizing its coefficients to base p for U(p) at large p involves only borrows of −1 or 0. A nonnegative value has a bounded number of digits. Each digit is either bounded or within bounded distance of p. This follows directly by propagating borrows from low to high. For Fᵢ all raw coefficients are nonzero, so its large digits occur exactly at its negative coefficient positions. The large digit positions for N=pᵢFᵢ(pᵢ) are shifted up by one.

Suppose two prime bases with disjoint large-digit positions are omitted for infinitely many T. After passing to an infinite subsequence, k is a fixed **integer-coefficient** polynomial K(T). For clarity, start with W=0 and k−W=O(T⁵). Given k−W=O(Tᵐ), choose one of the two bases p=T+a in which digit m−1 of k is bounded. Then the residue of k modulo pᵐ is O(Tᵐ⁻¹). Expand W(T) in T+a; the part below degree m is also O(Tᵐ⁻¹). Thus k−W is within O(Tᵐ⁻¹) of an integer multiple b pᵐ. The possible b are bounded; fix one by taking a subsequence and replace W by W+b(T+a)ᵐ. Iterating to m=1 leaves a bounded integer, which can also be fixed. Since 0<k≤N/2 and N is monic of degree five, the resulting polynomial K has degree at most four. Each omitted T+a divides K(T) as a polynomial: on the infinite subsequence it divides the constant K(−a).

### Which pairs of primes cannot be omitted?

Two among the first three cannot be omitted together. Their large-digit positions are disjoint, so use the preceding rigidity. Let x<y be the two primes and h=y−x. In base y the larger prime has just one large digit in N/y. The integer polynomials representing k/y and (N−k)/y add without carries. Their digits are each bounded or near y. At most one of the summands can have a near-y digit at that single position, and neither can have one anywhere else. After fixing the summand on a subsequence, it has entirely bounded nonnegative digits. These digits may be fixed on a further subsequence; as a polynomial in y the summand then has nonnegative coefficients and is nonzero. Yet it has the positive root h, because the other prime x=y−h divides both polynomials k/y and (N−k)/y. This is impossible.

The last two primes x=p₄ and y=p₅ cannot be omitted together either. Here also the two large-digit sets are disjoint. Put h=y−x, vⱼ=x−pⱼ for j=1,2,3, and Hⱼ=h+vⱼ. The polynomial column must have the form

    K = xy (A y² + B y + C),     A≥0,

where the coefficients are fixed integers. At any raw positive coefficient position of N/y, both summands must have nonnegative raw coefficients there. A negative coefficient would produce a digit near y, violating Lucas. At any raw negative position, the two summands cannot both have negative raw coefficients, as that would cause a carry.

In base y use K/y=(y−h)(A y²+B y+C) and N/y=(y−h)∏(y−Hⱼ). At position zero, comparison yields −H₁H₂H₃≤C≤0. At position two, comparison gives B−hA≥0. It follows that C−hB<0 at position one, since equality would force A=B=C=0. The complementary summand must have a nonnegative raw coefficient there. Comparing with the coefficient of y in N/y gives

    C−hB ≤ −H₁H₂H₃ − h Σ_{j<l}HⱼHₗ,
    B ≥ Σ_{j<l}HⱼHₗ.

In base x, K/x=(x+h)(A(x+h)²+B(x+h)+C). Its raw linear coefficient is at least 2hΣHⱼHₗ−H₁H₂H₃. The raw linear coefficient of N/x=(x+h)∏(x−vⱼ) is positive and equals hΣvⱼvₗ−v₁v₂v₃. The first lower bound exceeds this by 5h³+3h²Σvⱼ>0. This would make the complementary raw linear coefficient negative in a bounded digit position, a contradiction.

Since there are five primes, the two exclusions imply at most two omissions. Among permitted pairs, the largest possible product is p₃p₅.

### The witness attaining the minimum

Take x=p₃, y=p₅, h=y−x and ℓ=ceil(x/h). Here h≥2 whenever both large primes exist. For large x, write x=(ℓ−1)h+r with 0<r<h; a prime x>h cannot divide h or be divisible by h. Then

    yℓ = (ℓ+1)x + (h−r),    xℓ = (ℓ−1)y + r.

The base-x and base-y expansions of N divided by their respective primes both have positive constant coefficient at least h (it is the absolute product of four nonzero differences including h). Their digit in position one is the base minus a bounded amount. Thus both displayed expressions fit digitwise, since ℓ±1 is asymptotic to x/h. The column k=xyℓ is within the required range for all sufficiently large T and omits both primes. Squarefreeness and the other pair exclusions give the exact formula.

### Infinitely many products

Choose a sufficiently large number of distinct offsets of the form D·100^j, where D is divisible by all primes up to the number of offsets. This tuple is admissible: modulo small primes it occupies only zero and modulo larger primes it misses a residue by counting. Maynard's theorem gives infinitely many translates with at least five primes. Some fixed five-position subtuple recurs infinitely many times and inherits the separation condition. Along these N, f(N)/N^(3/5) tends to 1 and f(N)<N/P(N). The four-prime analogue has a different exact formula, established in the cited September project; the present five-prime result does not resolve an open version of the square-root infinitude question, which already has a public proof.

The exact script verify_five.py checks the sign table and a witness at T=100116221 for (0,2,6,18,66), with trial-division primality tests, Lucas digits and independent Legendre valuations. The computed gcd is the gcd at that column. The script does not enumerate all columns or identify a uniform numerical cutoff for the asymptotic theorem.

## Effective classification on fixed polynomial prime patterns

Fix distinct nonconstant polynomials P₁,…,Pᵣ in Z[T] of positive leading coefficient, and fixed positive exponents eᵢ. Consider parameters for which all Pᵢ(t) are distinct primes, and write N(t)=∏Pᵢ(t)^eᵢ. Beyond an effective threshold there is a fixed period such that on each residue class f(N(t)) is one fixed product ∏Pᵢ(t)^vᵢ. This statement does not assert infinitude of the simultaneous prime values.

For each possible vector of truncated valuations 0≤vᵢ≤eᵢ, ask whether there is 1<k≤N/2 having that vector. Use Kummer's carry criterion in each base Pᵢ(t) for adding k and N−k. Because all Pᵢ grow polynomially with degree at least one, a fixed number of digits suffices in every base. The constraints involve integer digits, carries 0 or 1, polynomial coefficients depending only on t, and the sums expressing k,N−k and N in each base. When vᵢ=eᵢ use ‘at least eᵢ carries’. The same digit constraints define an auxiliary predicate for all large integer t, including parameters at which the bases are composite; only the prime parameters are used to identify this predicate with binomial valuations.

To eliminate polynomial coefficients, split the finitely many integer variables bounded by a fixed polynomial in t into ordinary base-t digits of bounded length. Express inequalities using nonnegative slack variables with the same kind of height bound. After expanding a polynomial equality, its coefficient at every formal power of t is a fixed linear expression in these digits and constants, with magnitude O(t). Equality at the integer t is equivalent to the existence of carries from one coefficient to the next, starting and ending with zero. Those carries are bounded independently of t. Enumerate their finitely many values: the resulting conditions are ordinary linear integer equations and inequalities in t and the digits. By Presburger elimination the allowable t form an effectively eventually periodic set for each vector. Take a common period; the numeric ordering of the finitely many candidate products is eventually fixed by their polynomial coefficients. This yields the asserted residue-class formula. Fixed prime factors with growing cofactor are not handled by this bounded-digit argument.

References: [original question](https://www.erdosproblems.com/700), [site target](https://lefttosolve.com/p/Erdos700.erdos_700.parts.i), [four-prime prior result](https://github.com/aichiwuhuarou/jsp-000570-lean), [Maynard, Small gaps between primes](https://annals.math.princeton.edu/2015/181-1/p07).

## A uniform range of small cofactors

There is an absolute c>0 such that for almost every prime P in [X,2X], simultaneously for all 2≤m≤exp(c sqrt(log X)), one has f(mP)=m. This still does not give a classification for all cofactors.

Take c=1/100. Put M=floor(exp(c sqrt(log X))). For large X, P>m. A column not divisible by P has its binomial divisible by P by Lucas, hence its gcd exceeds m. At columns tP, 1≤t≤m/2, Lucas shows that P does not divide the binomial. It suffices to prove m divides every binom(mP,tP); the column P also gives the upper bound m.

Fix a triple (m,t,q) with 1≤t<m≤M and q a prime divisor of m. Let b=ceil(log_q(32m)), Q=q^b, and L=floor(log_Q X). At digit positions j=b,2b,…,Lb put θ_j=(P mod q^j)/q^j. A carry contribution to the q-adic binomial valuation at this position is

    I(θ_j) = floor(m θ_j) − floor(t θ_j) − floor((m−t) θ_j).

This 0/1 function on [0,1) has integral 1/2 and at most 2m interior discontinuities. Partition [0,1) into Q equal half-open intervals. Except for cells containing a discontinuity in their interior, the function is constant throughout a cell (it is right-continuous). At least Q/2−2m ≥ Q/4 cells are entirely good (value 1). The b digits ending at position j, using positions 1 through j for the digits with place values 1 through q^(j−1), determine this cell regardless of all lower digits. Under uniform P modulo Q^L the L disjoint blocks are independent. By the multiplicative Chernoff bound, the fraction with fewer than L/8 good cells is at most exp(−L/32).

Since Q≤32m q≤32M², one has L≥40 sqrt(log X) for sufficiently large X, whereas v_q(m)≤log M/log 2<L/8. Legendre's formula adds the nonnegative I(θ_j) over every position, so failure of divisibility by q^v_q(m) requires fewer than L/8 good cells. As Q^L≤X, counting integers in [X,2X] by periods gives O(X exp(−L/32)) exceptions. Union over at most M³ triples still leaves only O(X exp(−sqrt(log X))) exceptions, hence a vanishing relative fraction of primes by the prime number theorem. No independence among different bases or different t is assumed.
