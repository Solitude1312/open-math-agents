# Attempt to disprove the rainbow six-cycle assertion in the #811 brief

The original asks which graphs have the balanced rainbow property. A historic
specific question, and the Left to Solve target erdos-811, concerns C6. For a
counterexample to the latter, exceptions at arbitrarily large orders are needed.

## One-point blow-ups

Take a six-coloring of K_(q+1), with q=6h and h edges of each color at every
vertex. Mark one vertex infinity. Replace each other vertex i by t clones.
Between different types keep the base color; inside type i use the color
of i--infinity. Infinity remains one vertex. The result on qt+1 vertices
has ht edges of each color at each vertex: from an ordinary vertex the
(t−1) internal edges and the single infinity edge replace t copies of
the missing diagonal. Infinity sees t times each of its old edge counts.

A rainbow closed six-step walk on types, allowed to revisit ordinary types,
lifts to a simple rainbow cycle when a type has enough distinct clones for
all its occurrences. Infinity can occur only once. Conversely a genuine
cycle projects to such a walk. A base forbidding all such walks would give
an infinite counterexample family, even though the ordinary iterated full
lexicographic product is known to fail.

## The cyclic 12-type obstruction

Label the ordinary types by Z/12Z. Suppose adding one to the endpoint labels
adds one modulo six to the edge color. Normalize c(i,infinity)=i mod 6.
The entire interior table is controlled by a_1,...,a_6 in Z/6Z: the edge
between i and i+d for 1≤d≤6 has color i+a_d mod 6. The two descriptions for
antipodal types coincide because 6=0 modulo 6. The internal clone color is i.

For every one of the 6^6 possible tables there is a rainbow 6-cycle when each
ordinary type has at least two clones. This holds even without any degree
constraints. The certificate lists 581 partial assignments and one six-step
closed walk per partial assignment. The verifier builds the table entries
specified by the assignment, verifies the six edge colors and clone counts,
then checks that the cylinders cover all 46656 full assignments. Its output:

    verified 581 blockers, 46656 tables; 2 clones suffice; 9 witnesses involve infinity

Run python verify12.py. The standard-library script prove12.py regenerates the
certificate independently of the SAT search. For q=12u with gcd(u,6)=1,
restrict a cyclic template to the types 0,u,...,11u and infinity. Relabel
colors by multiplication by the inverse of u modulo six. This gives the same
12-type obstruction, so no template on this infinite family of circle sizes
can yield a counterexample.

blowup.py additionally investigated q=12 with only a threefold symmetry.
The solver found this stronger-symmetry-than-arbitrary case infeasible.
The symmetry-free 12-type search exhausted a conflict budget; its result is
unknown. cyclic.py also searched larger individual cyclic templates.
No conclusion about arbitrary balanced colorings follows from these searches.

## Main obstacle

A graphon with two equal parts, three color parities representing crossing edges
and the other three internal, can have uniform per-color degrees and no rainbow
C6: a closed cycle crosses a cut an even number of times but a rainbow uses
three crossing colors. For instance color two points by the sum of their
uniform Z/6 labels. The parity cut is not exactly balanced on 6h+1 finite
vertices. Known finite constructions differ from such a cut by only O(n)
edges, ruling out an unconditional positive-density-of-rainbow-C6 approach.
Source: https://itsdavis.com/solved-conjectures/docs/research-results/erdos-tuza-rainbow-triangles/
Original and target: https://www.erdosproblems.com/811 and https://lefttosolve.com/p/erdos-811 .
