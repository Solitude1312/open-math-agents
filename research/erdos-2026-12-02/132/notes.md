# Positive-density lines and circles for Erdős problem 132

Internal proof note, 2026-12-02. This is a restricted asymptotic result.

Fix c>0. If n tends to infinity and an n-point planar set has at least cn points on a line or circle, then the number of distances occurring between at most n unordered pairs is bounded below by a positive multiple of n depending on c. A hypothetical sequence with a bounded number of rare distances therefore has o(n) points on every line and circle.

Let H count rare lengths and D count all positive lengths. Pair counting gives
(n+1)D <= n(n-1)/2 + nH. On any allegedly bad sequence we may pass to H=o(n), so D <= n/2+o(n). This suffices for a linear lower bound by contradiction on a sequence with H/n tending to zero.

## A bound for overlaps of distance spectra

For finite real sets U,V with sizes between an and bn and |U+U|,|V+V| <= bn, the grid U x V has O_(a,b)(n^(2/3)) points on any strictly convex or strictly concave smooth graph arc. Translate the arc by every vector in U x V. Each of these at least a^2 n^2 arcs contains at least as many points of (U+U) x (V+V) as the original arc contained in U x V. Two distinct translates have at most one intersection, since the difference of two horizontal translates of the function is strictly monotone on the common interval. The Szemerédi–Trotter pseudoline incidence bound is O_b(n^(8/3)), which proves the assertion.

The following curves are covered by an absolute constant number of such arcs and exceptional endpoints:

- x^2-y^2=k with k nonzero, including horizontal and vertical translations.
- cos y=a+b cos x on [0,2pi]^2 with b>0 and (a,b) different from (0,1). Away from endpoints, the sign of the second derivative can change only at zeros of -ab+(1-a^2-b^2)cos x-ab cos^2 x. This polynomial vanishes identically only for (a,b)=(0,1). Any phase shifts can be accommodated by translating the angle variable and subdividing the bounded ranges.

All uses of small doubling follow from the standard Plünnecke–Ruzsa inequality. If |B-B| <= K|B| in an abelian group, then |2B-2B| = O_K(|B|) and |B+B| = O_K(|B|). One can first use Ruzsa's sum-difference bound |B+B| <= |B-B|^3/|B|^2 and then apply Plünnecke–Ruzsa to B. For angle sets lifted from R/(2pi Z) to [0,2pi), sumset cardinality on the line is at most twice its cardinality on the circle.

## A circle with h >= cn points

Take all h points on the circle C, of radius R>0, around the origin. The angle set B has |B-B|<=2D+1=O(n) in the circle group. For a point at positive polar radius s and angle theta, the squared distances to C are R^2+s^2-2Rs cos(x-theta), x in B. Each point sees at least (h-1)/2 positive lengths. Two such spectra for points at different positive radii s,t have O_c(n^(2/3)) common lengths. In fact equality is a translate of cos y=a+b cos x above, nontrivial since the radii differ.

Pick one point from each of K different nonzero polar radii. Their spectra have union of cardinality at least K(h-1)/2 - O_(K,c)(n^(2/3)). Choosing a fixed K>3/c contradicts D<=n/2+o(n). All points therefore lie on a bounded number of concentric circles plus the center. Pass to a subsequence so the number of radii is fixed and each circle's occupancy divided by n converges. Call a circle large if its limiting occupancy is positive. The large circles contain n-o(n) points. For each large circle i, with occupancy h_i, its inner-chord spectrum has at least (h_i-1)/2 lengths and squared-distance formula 2R_i^2-2R_i^2 cos(x), x in B_i-B_i. The input angles have size Omega(n) and sumset size O(n). The spectra of two distinct large circles have only O(n^(2/3)) common lengths by the cos-curve bound. Their union supplies at least n/2-o(n) lengths.

If C has any point off it other than the center, its pinned spectrum to C supplies at least (h-1)/2 further lengths up to O(n^(2/3)) overlaps with each large inner-chord spectrum. Equality of the unshifted constant and amplitude parameters for a pin of radius s and a chord circle i would require R^2+s^2=2R_i^2 and Rs=R_i^2, hence R=s, contrary to the choice. Consequently D >= n/2+cn/2-o(n), a contradiction. If only the center is off C, all occurring chord lengths except possibly the radius have multiplicity at most h and are rare. This is again a contradiction.

## A line with h >= cn points

Normalize this line to y=0, and let B denote the x coordinates of all points on it. Then |B-B|<=2D+1=O(n). Two pins at different absolute heights have squared distance spectra intersecting in O_c(n^(2/3)) lengths, because a collision obeys (x-a)^2-(y-b)^2=k for nonzero k. Each pinned positive spectrum has at least (h-1)/2 lengths. As in the circle argument, the points occupy a bounded number of absolute heights, hence a bounded number of horizontal lines.

After a subsequence, take all lines with positive limiting occupancy; they contain n-o(n) points. Denote the lowest of these lines by 0, with occupancy h_0 and coordinate set B_0, and label the others i>0; their occupancies are h_i and the number of large lines is s. Distances between lines 0 and i have squares x^2+delta_i^2 where x runs over B_i-B_0 and the nonnegative delta_i are mutually distinct. The mixed difference set has at most 2D+1 elements because each squared length determines at most two signed x values. The set E=B_i union B_0 therefore has O(n) differences and size Omega(n). Thus the sumset of B_i-B_0 is contained in 2E-2E of size O(n). The line-pair spectra for different i overlap in O(n^(2/3)) lengths by the hyperbola bound. The spectrum on line 0 supplies h_0-1 or more lengths. For i>0, the real difference set has at least h_i+h_0-1 members and taking absolute values loses at most a factor of two. The union therefore has D >= n/2 + s h_0/2 - o(n), again contradicting D <= n/2+o(n).

All O constants in a subsequence may depend on its finitely many positive limiting occupancies. This suffices for the claimed Omega_c(n) conclusion, since a contrary sequence would admit just such a subsequence.

The general problem remains open. Convex position of many points does not imply many points on a line or a circle.

Sources for standard tools: Székely, Crossing numbers and hard Erdős problems in discrete geometry, https://doi.org/10.1017/S0963548397002976 . For Plünnecke–Ruzsa see Petridis, New proofs of Plünnecke-type estimates for product sets in groups, https://arxiv.org/abs/1101.3507 . For the problem and existing multiplicity results see https://www.erdosproblems.com/132 and https://arxiv.org/abs/2505.04283 .

## A bounded-degree algebraic curve

For fixed d, the same conclusion holds if at least cn points lie on a real algebraic curve of degree at most d. At least cn/d of them lie on one irreducible component. If that component is a line or circle, the results above apply. Otherwise the Pach–de Zeeuw theorem gives Omega_d((cn/d)^(4/3)) distinct distances on it, contradicting D<=n/2+o(n). This corollary, like the preceding arguments, does not treat a convex layer on an unrestricted curve. Source: https://arxiv.org/abs/1308.0177 .
