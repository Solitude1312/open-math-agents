# Checking the proposed Ramsey-graph transfer for Erdős 667

Let C(p,q) be the polynomial growth exponent in Problem 667. In complement
graphs the local condition is that every p points are missing at least q
edges, and the objective is the minimum independence number. An equality
C(p,2)=C(p,3) at any p≥4 would disprove the main conjecture.

The tempting model has flags (v,f) with f(v) nonzero in vector dimension t,
and mutual annihilation at each adjacent pair. The following rank observation
really does hold in this model: on t+2 vertices with only two possible
nonedges, intersecting nonedges would leave a (t+1)-clique. Disjoint
nonedges instead give an evaluation matrix with t−2 scalar nonzero blocks
and two 2-by-2 blocks with nonzero diagonal. Rank ≤t makes both 2-by-2
blocks rank one and makes the whole matrix rank exactly t. Consequently
the point and functional lists span their ambient spaces. Proportional
rows and columns in either block then identify the corresponding pair of
projective flags. Distinct flags rule this out. This does not supply any
bound on the independence number for this model.

Bradač's tight result (arXiv:2605.28793v3, §2.5, Lemmas 2.11–2.12) uses
incident flags in dimension t+1: f_i(v_i)=0, and the forward edge i<j
requires f_j(v_i)=0 and f_i(v_j) nonzero. It cannot be substituted in
the preceding rank argument. There is an explicit obstruction for every
t≥2. Over a prime field of characteristic >t, in the basis e_1,...,e_(t+1)
take first t flags (e_i, Σ_{l>i}e_l*), then t flags
(e_(t+1)+Σ_{l<i}e_l, e_i*). All points and all hyperplanes separately
are distinct. Within each half every ordered pair is an edge. Across the
halves the late functional on the early point is the Kronecker delta;
the other evaluation is an integer from 1 through t. Thus the only absent
edges pair equal indices from the two halves. In particular the first t+2
vertices have just two absent edges. ordered_counter.py separately tests
the construction in dimensions 2..16 by computing the actual dot products.
This refutes the deterministic transfer. It does not rule out a specially
chosen induced subgraph or a different construction.

There is a further necessary consequence of a successful plateau argument.
The elementary maximum-degree recursion gives C(p,q)≥a/(1+a) for
a=C(p−1,q) in the applicable range: on Δ neighbors one has the
(p−1,q) condition, and greedy independence is at least n/(Δ+1).
For q=2 the p=3 base exponent is 1, and K_(p−1)-free Ramsey examples
give the reverse bound, so C(p,2)=1/(p−2). If C(p,3) attained this same
exponent, iterating the recursion from 4 to p forces C(4,3)≤1/2.
The (4,3) complement condition forbids every C4 and gives an independent
set of size Ω(sqrt(n)) by the standard C4-free edge bound. A plateau would
therefore supply C4-free graphs of independence n^(1/2+o(1)) on unbounded
orders. That would also refute the polynomial Ramsey improvement in #159.
No such graph family or proof of either open main was obtained.

Sources:
https://www.erdosproblems.com/667
https://arxiv.org/html/2605.28793v3#S2.SS5
https://www.erdosproblems.com/159
