# Affine completion attempt for Erdős 617

For an odd prime q consider F_q² plus infinity and q edge colors. In the affine
plane without infinity, giving each nonvertical parallel line class its slope
color ensures no independent set for that color has more than q points.

The restricted search keeps q−s lines in each direction fixed. Horizontally the
s exceptional heights form T. The other colors arise from the shears
(x,y) → (x+j,y+jx+j²/2), with the infinite vertex fixed and colors translated by j.
For each color we seek the stronger certificate that its exceptional qs affine
points plus infinity have independence number at most s. This suffices for the
full problem: an independent set can include at most one point from each of
the other q−s cliques. It is an additional search restriction.

## A necessary lower bound on the number of exceptional lines

Write Z for the color-zero neighbors of infinity in the s exceptional rows and
z for its size. Each shear orbit has q points and contributes at most one point
to Z, so z ≤ q. Consider a retained line L of nonzero slope j. Its s points in
the exceptional rows form a clique of color j, hence contain no edge of color
zero. The local independence certificate forces Z to hit those s points.
Therefore in each of the q−1 nonzero finite directions Z meets at least q−s
parallel lines, giving z ≥ q−s.

Each such line contains at most s points of Z. If its occupancy is h>0, it
contributes at most s(h−1)/2 pairs. In each of these directions the sum is at
most s(z−q+s)/2. Vertical lines have occupancy at most s and together
contribute at most (s−1)z/2. A single horizontal line contains points from
only (q+1)/2 shear orbits, indexed by y−x²/2, so the horizontal contribution
is at most (q−1)z/4. Adding all directions yields

    z(z−1) ≤ ((q−1)/2 + s−1)z + (q−1)s(z−q+s).

For s≥2 the difference of the left and right sides is decreasing for
q−s ≤ z ≤ q (its derivative is 2z − (q−1)/2 − q s). In particular at z=q
that difference is nonpositive. Thus necessarily

    q((q+1)/2−s) ≤ (q−1)s².

For example this excludes any fixed s≥2 for all sufficiently large q. This
bound uses the shear symmetry and the core independence certificate and
makes no assertion about unrestricted balanced colorings.

## q = 11

first.py enumerates all types of T of sizes 4 to 10 up to translation and
nonzero square scaling. Besides the monocolor lines, each transversal of the
s rows whose every pair has a fixed nonzero color forces one of its members
into Z. We imposed all these clauses, with at most one point per shear orbit.
verify_first.py rebuilt forced cliques from explicit affine line sets and
checked satisfiability using a different SAT solver (Glucose instead of
CaDiCaL). The orbit counts and surviving counts were respectively
(6,0), (10,0), (10,0), (6,0), (3,2), (1,1), (1,1).

complete.py seeks a complete coloring in the remaining four representatives.
It worked with necessary fixed-line constraints and added violated independent
sets by separation. The exploratory runs stopped at their conflict or round
budgets. There was neither a feasible full coloring nor an infeasibility verdict
for any of these four completions.
