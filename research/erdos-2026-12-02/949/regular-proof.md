# Sum-free sets in rational vector spaces of regular uncountable cardinality

**Theorem.** Let `V` be a rational vector space of regular uncountable cardinality κ. If `S ⊂ V` satisfies `(S+S) ∩ S = ∅`, there is `A ⊂ V` of cardinality κ with `(A ∪ (A+A)) ∩ S = ∅`. In particular this proves Erdős problem 949 when the continuum is regular, including under CH.

Call elements of S red and all others blue. Let D = ℤ[1/2]. Call a set admissible if it and all of its sums of two elements, allowing equal elements, are blue. Throughout suppose, for a contradiction, that every admissible set has size strictly less than κ. A small set means one of size strictly less than κ. Regularity permits unions of a small family of small sets. We also use that for a small infinite set K the collection of all finite tuples of elements of K, together with finitely many rational or integer coefficients, is small.

## 1. A subspace meeting every red fiber

If S is empty the conclusion holds with A = V. Otherwise choose s₀ ∈ S. By Zorn choose a maximal admissible set A₀, which is small by the contradiction hypothesis. Set H = span_Q(A₀ ∪ {s₀}), also small.

Every H-coset contains a red point. Indeed, if x+H were entirely blue, each y ∈ x+H is blue and y+A₀ is entirely blue. This coset differs from H because s₀ ∈ H. Thus no such y belongs to A₀. By maximality, 2y must be red. Consequently 2x+H is entirely red. Adding s₀ to any point of 2x+H produces a sum of two red points still in that entirely red coset, a contradiction. Every coset of every subspace K containing H therefore contains a red point.

## 2. Dyadic interpolation outside a small set

For each fixed d ∈ V the set of z for which z−d and z+d are red but z is blue is small. Otherwise these z themselves form an admissible set of size κ, since z+z′ = (z+d)+(z′−d) is blue, including when z=z′.

For every fixed a ∈ V and dyadic q∈[0,1], there is a small exceptional set E(a,q) such that

    z, z+a ∈ S and z ∉ E(a,q) imply z+qa ∈ S.

For q with denominator 2ᵐ, successively bisect the segment from z to z+a. The possible errors at the finitely many interpolation nodes are translates of the small midpoint-error sets for the fixed directions a/2ʲ, 1≤j≤m. Their union is small.

Fix any small rational subspace K containing H. Outside a small set of K-cosets, S intersected with the coset is midpoint convex. Indeed, all midpoint errors inside one K-coset belong to the union of the exceptional point sets for d∈K. That union is small. Taking the cosets of its members preserves smallness. Such a section is closed under every finite dyadic convex combination, by iterating arithmetic means.

## 3. The difference module avoids the red set on almost every coset

For a K-coset g+K write T(g) = {u∈K : g+u∈S} and L(g) = span_D(T(g)−T(g)) ⊂ K. Changing g by a member of K translates T and leaves L unchanged.

**Claim.** For every small rational subspace K containing H, outside a small set of K-cosets one has L(g) ∩ S = ∅.

If the claim fails, choose κ distinct K-cosets violating it, with representatives g, and discard the small set on which midpoint convexity fails. For each remaining g choose s ∈ L(g) ∩ S. Then s≠0. Writing s as a finite D-linear combination of differences of members of T(g), we can find points u⁺,u⁻ ∈ T(g) with u⁺−u⁻=s/2ᵐ for some integer m≥0. To see this, clear a power-of-two denominator, reverse differences to make the integer coefficients nonnegative, and divide their sum by a power of two at least as large as the sum of the multiplicities. Fill the unused weights with the same point of T(g) on each side. These are two dyadic convex combinations. Subdivide the resulting segment into four equal pieces. This gives w₀,…,w₄ ∈ T(g) with wⱼ₊₁−wⱼ=s/2ᴹ, M=m+2. Set q=2⁻ᴹ. Choose any u∈T(g) and v∈K with qg+v∈S, using Section 1.

For 0≤j≤4 put

    hⱼ = (v+wⱼ−(1−q)u)/(2q) ∈ K.

They form an arithmetic progression of step s/2. At least one g+hⱼ is an admissible singleton, meaning that both g+hⱼ and 2g+2hⱼ are blue. Otherwise color j with the first color if g+hⱼ is red and the second color otherwise. Any two first-colored positions two apart yield red points differing by s, impossible since s is red. Any two adjacent second-colored positions yield red double points differing by s, likewise impossible. Five positions cannot be colored this way. Explicitly, the middle position 2 cannot have the second color, since positions 1 and 3 would both have the first color. If 2 has the first color, then 0 and 4 both have the second color, forcing 1 and 3 to have the first color, again impossible.

The data s,M,u,v,w₀,…,w₄ and a successful index j have only a small number of possible tuples. By regularity one tuple works for κ representatives. Denote its hⱼ,wⱼ by h,w and work only with these representatives. For any fixed earlier representative g the direction a=g+2h−u is fixed. If for a later representative g′ we have g+g′+2h red and g′+u outside E(a,q), the two interpolation endpoints g′+u and g′+u+a are red. Their q-interpolant is red, but equals

    g′+u+q(g+2h−u) = (g′+w)+(qg+v),

the sum of two red points. Thus there are fewer than κ possible bad later representatives for this g. Recursively take κ of them, at each stage omitting previously chosen representatives and the small forbidden sets for all earlier g. The resulting g+h form an admissible set of size κ. This contradiction proves the claim.

## 4. Generic normalized sections and the coset inclusion

Fix a rational linear complement W of H in V, so |W|=κ. For x∈W and r>0 rational put

    Pᵣ(x) = {u∈H : r(x+u) ∈ S},
    Lᵣ(x) = span_D(Pᵣ(x)−Pᵣ(x)),
    Cᵣ(x) = u+Lᵣ(x) for any u∈Pᵣ(x).

These sets Pᵣ are nonempty by Section 1. Also Pᵣ∩P₂ᵣ=∅ for every x. For each fixed r, Pᵣ(x) is midpoint convex except for a small set of x, by Section 2 and injectivity of x↦rx+H on W.

**Claim.** For each fixed positive rational r and positive dyadic q, outside a small set of x∈W one has, for all u∈Pᵣ(x), w∈P_qr(x),

    (u+w)/2 + Lᵣ(x) ⊆ Pᵣ(x) ∪ P₂ᵣ(x).                       (1)

If (1) fails at κ elements x, for each choose u,w and a counterexample h in the indicated coset, along with a finite witness to 2h−u−w ∈ Lᵣ(x). Such a witness consists of points in Pᵣ(x) and coefficients in D expressing 2h−u−w as a sum of differences. Thin by regularity to κ elements x with common u,w,h and the same finite witness. The elements r(x+h) and their doubles are blue by choice of h.

For each earlier x, take Kₓ=H+ℚx, a small subspace. For a later y∈W discard those for which the coset ry+Kₓ is exceptional in Section 3. There are fewer than κ such y, since each exceptional coset has size |Kₓ|<κ, the number of such cosets is small, and multiplication by r is injective. On any other such coset its red difference module M⊂Kₓ avoids S. If r(x+y+2h) were red, its difference from the red point r(y+u) would give r(x+2h−u)∈M. For each pair b,c in the fixed finite witness, r(y+b) and r(y+c) are red on the same coset, hence r(b−c)∈M. Combining them gives r(2h−u−w)∈M. Subtraction followed by multiplication by q gives qr(x+w)∈M. This is red because w∈P_qr(x), a contradiction. A recursion of length κ then produces an admissible set of the points r(x+h), exactly as in Section 3. This proves (1).

There are only countably many r,q under consideration. Fix x outside their exceptional sets, and outside those for midpoint convexity, then suppress x from the notation.

## 5. Dyadic affine cosets coincide at consecutive doubled scales

Fix r. We first prove Lᵣ⊆L₂ᵣ. If some w∈P₂ᵣ lies outside Cᵣ, choose u∈Pᵣ. The coset (u+w)/2+Lᵣ is disjoint from Cᵣ, since Lᵣ is closed under multiplication by 2 and 1/2. By (1) it lies entirely in P₂ᵣ, so its differences give Lᵣ⊆L₂ᵣ. In the other case P₂ᵣ⊂Cᵣ. Take z∈P₂ᵣ. Applying (1) with q=1 and w=u yields Cᵣ⊆Pᵣ∪P₂ᵣ. If d∈Lᵣ lay outside L₂ᵣ then z±d would both be in Cᵣ and outside C₂ᵣ. They would therefore both be in Pᵣ. Their midpoint z would also lie there, contradicting Pᵣ∩P₂ᵣ=∅.

The cosets Cᵣ,C₂ᵣ must meet. Otherwise their images modulo L₂ᵣ are distinct points, since Lᵣ⊆L₂ᵣ. The midpoint of representatives u∈Pᵣ,w∈P₂ᵣ is in neither coset: multiplication by 2 is invertible on H/L₂ᵣ. This contradicts (1) with q=2. It follows that Cᵣ⊆C₂ᵣ. For any q as in (1), any w∈P_qr and any u∈Pᵣ, their midpoint belongs to Pᵣ∪P₂ᵣ⊂C₂ᵣ. As u∈C₂ᵣ, this also puts w in C₂ᵣ. Hence C_qr⊆C₂ᵣ.

Use the last inclusion at the scale r/2 with q=4 to get C₂ᵣ⊆Cᵣ. We conclude that

    Cᵣ=C₂ᵣ=Pᵣ ⊔ P₂ᵣ,                C_nr⊆Cᵣ for every positive integer n.       (2)

Here the covering of Cᵣ follows again from (1) with w=u and q=1.

Choose h∈C₆₀. It belongs to Cⱼ for j=1,…,5 by (2). Color j with the first color if h∈Pⱼ, and with the second color otherwise. In the latter case h∈P₂ⱼ. Neither color contains a Schur triple i+j=k, allowing i=j: for the first color, i(x+h),j(x+h),k(x+h) would all be red, and for the second color their doubles would all be red. But the Schur number for two colors is 4. Directly, if 1 is red and no monochromatic Schur triple exists, then 2 is blue, 4 red, 3 blue (from 1+3=4), and 5 is forced blue by 1+4 and red by 2+3. The same argument applies on interchanging colors. This contradiction completes the proof.

The regularity assumption enters both when thinning a set of size κ by small witness data and when omitting all the exceptional sets attached to earlier selections in the recursions. A real continuum of singular cardinality is not covered by this proof.
