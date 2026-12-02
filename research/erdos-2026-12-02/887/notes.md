# Near-square-root divisors and quadratic polynomials taking square values

Erdős problem 887 asks for an absolute K which works for every fixed C>0 and all sufficiently large integers n, counting divisors in the *open*, upper interval (sqrt(n), sqrt(n)+C n^(1/4)). The threshold for n may depend on C. The results below give an unconditional sharp bound on one infinite class of constructions and a conditional bound for the unrestricted question. No general unconditional proof is asserted.

## The reduction for unrestricted integers

Put H=floor(2 sqrt(n)). For a counted divisor d, let e=n/d, z=d+e−H, and y=d−e. Then

    0 < d+e−2sqrt(n) = (d−sqrt(n))²/d < C²,
    y² = (H+z)²−4n.

Distinct upper divisors have distinct integer offsets z since x+n/x increases strictly for x>sqrt(n). All offsets lie in the fixed finite interval [1,ceil(C²)]. If seven upper divisors occur for infinitely many n at this C, we may fix seven distinct offsets by passing to an infinite subsequence.

For those offsets the seven integers y_i give an integral point [1:y_1:…:y_7] on Pasten's generalized Büchi surface X_7. Indeed the polynomial Z²+2HZ+H²−4n is monic and gives y_i² at each fixed offset. The surface is smooth and of general type. Its trivial lines correspond to square polynomials. The discriminant here is 16n>0, so these points lie off the trivial lines. Distinct n produce distinct points, since the values at two offsets recover the two coefficients.

Pasten constructs a symmetric two-differential with twist O(7−r) on X_r for r≥6. At r=7 the twist is trivial. If the normalization of an irreducible curve is a projective line, the restricted differential vanishes there because the square of its canonical bundle has degree −4. Such a curve is therefore integral for the differential. Pasten's classification of its low-genus integral curves leaves only the trivial lines. Consequently, any nontrivial irreducible curve on X_7 has positive geometric genus. Siegel's theorem implies that its intersection with the chosen affine chart contains only finitely many points with all y_i integral. The result applies over a number field of definition of any of the finitely many components. Curves lying entirely at infinity contain none of the exhibited affine points.

It follows **unconditionally** that the infinite seven-offset family would be Zariski dense on X_7. Under the Bombieri–Lang conjecture for surfaces the rational points cannot be Zariski dense, hence **conditionally K=6 works for all integers**. One must not use this last statement as an unconditional solution. Pasten's direct number-field theorem concerns eight values; passage to seven here uses integrality and the untwisted differential. A further unconditional consequence is that a fixed algebraic curve in the plane of the two coefficients cannot support such a seven-offset family: the inverse image of the curve under the finite affine square-root map has dimension at most one.

References: [Pasten, author version, Lemma 8.7, Corollary 8.8, Lemma 9.1](https://people.math.harvard.edu/~hpasten/preprints/pAdicTAMS.pdf); [arXiv version, Lemma 5.7, Corollary 5.8, Lemma 6.1](https://arxiv.org/abs/1003.1969); [Siegel's theorem, §1.2](https://doi.org/10.1007/s00209-022-03030-7).

## Sharp unconditional bound on a fixed monic octic

**Theorem.** Let N(T) be any fixed monic degree-eight polynomial with integer coefficients. For every fixed C>0, all sufficiently large positive integers t have at most five divisors of N(t) in the interval in the original question. Five is attained for infinitely many t for a particular fixed N and C. The threshold in this theorem can depend on N as well as C. The theorem counts *all* integer divisors at the specializations, including divisors that do not come from polynomial factors.

Let M(T) be the polynomial part of 2sqrt(N(T)) at positive infinity. It has rational coefficients, degree four and leading coefficient two; cancelling the remaining nonnegative Laurent powers gives 2sqrt(N(t))−M(t)=O(1/t). For large t, the possible s=d+e−M(t) belong to a bounded set of rationals with a common fixed denominator. If the upper bound failed, six specific distinct s would recur together infinitely often. Write

    F_s(T) = (M(T)+s)²−4N(T).

Each F_s(t) is then a nonzero square of an integer. Discard the identically zero polynomial, which cannot correspond to the strict interval. All these polynomials have degree at most four, and at most one has degree less than four: the coefficient of T⁴ depends affinely on s with nonzero slope. Call s ordinary if F_s is a square over C(T). It is then the square of a polynomial. A constant square factor over C can also be taken over Q whenever the rational polynomial in question takes nonzero rational square values at infinitely many rational parameters, by factoring in Q[T] first.

### At most two nonordinary offsets in an infinite simultaneous pattern

On the affine curve with coordinates T and Y_s, impose Y_s²=F_s(T) for the finitely many fixed offsets. Infinitely many integer points lie on one irreducible component. After base change, the function field of the component is the multiquadratic extension of C(T) obtained by adjoining all the square roots. If necessary take a number field of definition of a geometric component; distinct components meet in only finitely many points. Since the Y_s are integral over the affine T-line, the points at infinity of the normalization are exactly the points above infinity in the T-line. Siegel's theorem gives genus zero and at most two such points.

If the dimension of the span of square classes is r, the extension has degree 2^r. Over C every ramification inertia group is cyclic and has order at most two here. Thus infinity has at least 2^(r−1) inverse images, and r≤2.

- In rank zero there are no nonordinary offsets.
- In rank one, all nonordinary F_s have the same nontrivial square class and share a finite root of odd multiplicity. At a fixed T there are at most two offsets with F_s(T)=0 because this equation is monic quadratic in s.
- In rank two, infinity must ramify. The Hurwitz formula gives exactly three branch points for this degree-four genus-zero cover (each contributes 2), including infinity. Exactly one F_s is of odd degree, as all but at most one have degree four. Its odd finite branch locus uses exactly one of the two finite branch points. Every nonordinary even-degree F_s must use both finite branch points, by parity. They and the odd-degree polynomial all vanish at the branch point used by the latter, so again there are at most two nonordinary offsets.

Consequently if at most three offsets are ordinary, the total is at most five.

### Structure when at least four offsets are ordinary

An ordinary offset gives N=P Q, where P,Q=(M+s ± sqrt(F_s))/2 are monic quartics with deg(P−Q)≤2. They therefore have the same coefficient of T³. Label the eight complex roots of N as eight separate occurrences even in the presence of multiplicities. Encode each factorization by a sign row of length eight, with four signs of each kind, splitting the roots into the two quartics. Every selected half has the same sum of roots. For two distinct offsets the rows can neither coincide nor be opposite, because an unordered factorization determines its trace and hence the offset. If two rows differ in just two coordinates, the swapped roots must be equal, which again gives the same unordered factorization. Distance six is excluded by reversing one row. Hence any two of our rows have Hamming distance four and are orthogonal.

Take any four rows. On the eight labelled positions, each two-coordinate sign pattern occurs twice. For any three rows the eight pattern counts are of the form 1+h times the pattern parity in the following precise sense: the count at signs (u,v,w) is 1+h uvw. This follows by expanding the counts in the sign basis, since all the one- and two-coordinate marginals are uniform. The integer h is 0 or ±1. Thus the triple is either uniform or its third row is plus or minus the product of its first two.

If every triple of rows were uniform, label the eight roots by the three signs of the first three rows. The fourth sign function is orthogonal to the constant, the three coordinate signs, and their three pairwise products. It is thus ± the product of all three signs. The complex-valued function giving a root at each sign label is orthogonal to all four rows, since the root sums match. Its four odd-degree sign coefficients vanish. It therefore gives equal roots at opposite labels. Each of the four rows takes one member of every such identical pair, so all four factorizations are identical. This contradicts the distinct offsets.

Otherwise three rows have the form u,v,±uv. The four cells indexed by the pair (u,v) have size two. The sums of the two roots in these cells are all equal, since their three nonconstant sign coefficients vanish. After translating the polynomial variable by the common mean of the cells, the two roots in each cell are opposite. Orthogonality and balancedness force the fourth row to take one root in each cell. This argument does not assume simple roots.

In the new coordinate X the quartics of that fourth factorization are P(X)=X⁴+E X²+L X+G and P(−X); the cubic term is zero because the chosen half has root sum zero. Measured now relative to their trace, the pencil of square tests is

    F_s(X) = 4s X⁴ + 4(L²+Es)X² + s²+4Gs.

This translation and constant relabelling of offsets preserve the preceding geometric argument. The mean is rational, since it is the mean of all roots. For s≠0 an ordinary polynomial must be the square of an even quadratic (its cubic coefficient vanishes). Consequently s satisfies

    s³+(4G−E²)s²−2EL²s−L⁴=0.

There are at most three such s, plus possibly s=0. For a nonordinary quartic with nonzero constant term, either its two roots as a quadratic in X² agree (making it ordinary), or they are distinct and nonzero. The latter gives four distinct simple roots in X. Its square-root double cover has genus one, by Hurwitz, and so the infinitely many integral specializations are impossible by Siegel. Therefore any nonordinary offset has zero constant term. With s=0 already ordinary, the only candidate is s=−4G. This proves the asserted upper bound of five.

### Sharpness and verification

The known five-divisor example of m-czech (July 2026) is itself a monic octic, N(T)=(T²−1)(T²−4)(T²−16)(T²−49). To see sharpness in this subfamily, take z²−224T²=260 along the integral orbit starting from (T,z)=(1,22) and advancing to (15T+z,224T+15z). The norm is preserved and T grows without bound. With M=2T⁴−70T² the three partitions of the four quadratic factors into two pairs give offsets 788, 212, 113. Taking quartics with signed shifts (1,2,4,−7) and their negatives gives −112. For the last pair use M/2+56 ± Tz; the Pell equation gives their product N and their trace offset 112. For large T the larger member of each pair exceeds sqrt(N), and their five normalized deviations (larger member minus sqrt(N), divided by N^(1/4)) tend respectively to 30, 18, 15, 0 and 2sqrt(56). Thus C=31 suffices. The lower example and its formalization predate this investigation. [Source and prior formalization](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/887.lean).

The independent standard-library script verify.py checks the two combinatorial alternatives over every quadruple of mutually orthogonal unordered sign rows, giving 840 cases of the dependent-triple alternative and 210 cases of the fourth-product alternative. It also checks the five exact divisor pairs, their traces, and the radical-free open-window inequality for the first fifteen positive large inputs in the displayed Pell orbit. The numerical checks concern these finite components. The octic upper bound relies on the argument and the named classical theorems above, not on sampling integer inputs.
