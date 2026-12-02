# The singular-cardinal branch of Erdős 949

Let $V$ be a rational vector space of infinite cardinality $\kappa$, let $S$ be sum-free, and say $A$ is admissible when $A$ and $A+A$ miss $S$. The regular-cardinal proof in this directory uses regularity both to fix witness data and to run its independence recursions. The observations below apply to singular cardinals but do not finish those two steps.

## Uniform-ultrafilter reduction

Write $E_h=\{x:x-h,x+h\in S,\ x\notin S\}$. If any $E_h$ has cardinality $\kappa$, it is an admissible set by adding $x+h$ and $y-h$. Therefore assume all $E_h$ have cardinality less than $\kappa$.

For a uniform ultrafilter $p$ on $V$, put $T_p=\{a:S-a\in p\}$. If $a,b\in T_p$, the common red endpoints $x+a,x+b$ occur on a $p$-large set of $x$. The exceptional midpoints among them lie in a translate of $E_{(a-b)/2}$ and hence are $p$-null. Thus $T_p$ is midpoint convex on the whole space. Moreover $T_p-T_p$ misses $S$: if $a-b$ were red, the red terms $x+b$ and $a-b$ would have red sum $x+a$ for a suitable $x$ in the intersection.

If $|T_p|=\kappa$, fix $t\in T_p$ and set $A=(T_p-t)/2$. Each $(a-t)/2$ lies in $T_p-T_p$ by taking the midpoint of $a,t$, and each pair sum $(a+b)/2-t$ lies in $T_p-T_p$ as well. Hence $A$ is admissible of size $\kappa$.

Consequently a counterexample must have the following additional property: from any $\kappa$ distinct translates $S-a$ one can select finitely many whose common intersection has size $<\kappa$. Otherwise those translates together with the co-small filter extend to a uniform ultrafilter with $|T_p|=\kappa$. Equivalently $S$ is absent from every ultrafilter product of two uniform ultrafilters on $V$.

As a special case, if a finite union of translates of $S$ is thick in the ordinary finite-pattern sense, then the conclusion already follows. Indeed one may take a minimal translation-invariant subflow of the uniform ultrafilter space containing some $p$ with $S\in p$. The return set $T_p$ is then finitely syndetic, hence has cardinality $\kappa$.

## A valid assembly lemma

Let $\theta=\operatorname{cf}(\kappa)$ and $\lambda_i>\theta$ be regular cardinals tending to $\kappa$. Suppose a bad-edge graph has independent sets $B_i$ of size $\lambda_i$ and that each vertex has degree $<\kappa$ in their union. In each $B_i$, partition the vertices into $\theta$ possible bounds for their degrees; a subfamily of size $\lambda_i$ has uniform bound $\mu_i<\kappa$. The entire neighborhood of that subfamily has size $\le\max(\lambda_i,\mu_i)<\kappa$. Recursively for $\theta$ stages, choose a new thinned block larger than the union of the neighborhoods of all previously chosen blocks, omitting that union and the earlier vertices. The cardinalities can be made cofinal. Their union is independent of size $\kappa$.

The regular-cardinal witness argument gives small degrees only within fixed witness types. Cross-type small degrees remain unproved.

## Why small uniform-ultrafilter traces cannot replace a global degree bound for arbitrary graphs

In models with an $\omega_1$-Suslin tree $T$ and a singular $\kappa$ of cofinality $\omega_1$, replace each node at level $i$ by a disjoint independent block of size $\lambda_i$, with $\lambda_i$ regular and cofinal in $\kappa$. Join entire blocks precisely when their nodes are strictly comparable. Independent sets are supported on antichains and hence on countably many nodes. Their cardinalities are $<\kappa$, while the individual blocks have unbounded sizes below $\kappa$.

Let $p$ be a uniform ultrafilter on the new graph. For each node $t$, all its ancestor blocks together have size $<\kappa$. The set of nodes whose strict descendant blocks are $p$-large is a chain, since incomparable nodes have disjoint descendant cones. It is therefore countable. Thus $\{v:N(v)\in p\}$ has size $<\kappa$ for every uniform $p$. Purely graph-theoretic sparse traces and arbitrarily large independent sets below $\kappa$ do not suffice for assembly in ZFC.

This graph can even occur on the basis vectors of a sum-free example, by including only $e_v+e_w$ for graph edges and nothing else. The whole vector space in that example has admissible sets of size $\kappa$ in other grades, so this construction does not refute Erdős 949.

## Uniformly bounded translate intersections

Assume $|S|=\kappa$ and $\sup_{d\ne0}|S\cap(S-d)|=\nu<\kappa$. Take two distinct anchors $s,t\in S$. The sets of $x\in S$ for which $2(x+s)\in S$ and $2(x+t)\in S$ overlap on at most $\nu$ points: the two red double points have difference $2(t-s)\ne0$. One anchor, say $s$, therefore has $\kappa$ choices with blue doubled point. The vertices $x+s$ are themselves blue. A fixed such $x$, after discarding $x=-2s$, has at most $\nu$ forbidden neighbors $y$, since $y$ and $y+x+2s$ would both be red. Uniform boundedness lets the ordinary transfinite greedy construction give an admissible set of size $\kappa$, even for singular $\kappa$.

## A square-bracket partition consequence of pointwise small intersections

Assume $\operatorname{cf}\kappa>\omega$, each nonzero translate intersection $S\cap(S-d)$ is small, and there is no admissible set of size $\kappa$. Choose a $\mathbb Q$-linearly independent $X\subset S$ of size $\kappa$, and countably many different red anchors $s_j$. This choice is possible since a vector space over a countable field with fewer than $\kappa$ basis vectors has cardinality below $\kappa$. For each pair of anchors, discard from $X$ the small set where both doubled vertices are red. After these countably many deletions every $x$ has at most one offending anchor; thin to a $\kappa$-sized class where the offending index is fixed, or absent, and discard that index.

For fixed $i\ne j$, a pair $x,y$ whose translated sums $x+y+2s_i$ and $x+y+2s_j$ are both red has $x+y$ in a fixed small set. Linear independence makes each unordered pair uniquely recoverable from its sum. Remove all endpoints of such pairs for all pairs of anchors; this discards $<\kappa$ vertices. Remove the countably many possible $x=-2s_j$ as well.

On the remaining set, define $G_j$ by declaring $xy$ to be an edge if $x+y+2s_j\in S$. Each graph has all degrees $<\kappa$. Any independent set of $G_j$ would yield an admissible set of the same size upon translation by $s_j$. The assembly lemma therefore bounds its possible independent cardinalities by a fixed $\nu_j<\kappa$. Since $\operatorname{cf}\kappa>\omega$ is uncountable, there exists a single cardinal $\lambda<\kappa$ larger than every $\nu_j$ when $\kappa$ is singular. The graphs are edge-disjoint. Assign their edges their respective countably many labels and give any unassigned edge label zero. Every subset of size $\lambda$ sees all labels. Thus this class of potential counterexamples forces $\kappa\nrightarrow[\lambda]^2_\omega$ for some $\lambda<\kappa$.
