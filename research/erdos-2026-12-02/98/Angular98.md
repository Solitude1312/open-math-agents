# Polar-angle differences and Euclidean chord lengths

Erdős problem 98 asks whether the number of Euclidean distances in a planar set with no three collinear and no four concyclic is superlinear. The following partial results rule out classes of radial perturbations of circle configurations.

## Elementary power bound for the joint count

The qualitative joint-count result below admits a stronger elementary proof. For any observation point $O$ and any such $n$-point set,
$$\#\{(\arg(Q-O)-\arg(P-O),|P-Q|):P\ne Q,\ P,Q\ne O\}\gg n^{11/9}.$$

Discard $O$ and retain one point per ray, leaving $m\ge(n-1)/2$ angles forming $A$ in the circle group. Let $D_h$ be the number of lengths at a directed difference $h$ and $S=\sum_hD_h$. Put $D_0=0$; then $|A-A|\le S+1$. The ordered additive energy $E$ counts angle quadruples $a,a+h,a+h+k,a+k$ and, by Cauchy–Schwarz applied to the multiplicities of equal differences, satisfies $E\ge m^4/(S+1)$.

Tuples with $h$, $k$, or $h+k$ equal to $0$ or $\pi$, or with $h=k$, contribute $O(m^2)$ in all. For example, fixing the diagonal $h+k$ leaves its first endpoint and one neighboring angle to choose. In the other cases all four angles are distinct and the radial directions of the diagonal endpoints are not collinear. For each fixed $h,k$, consider the two triangles on this diagonal. Both cannot be concyclic with $O$, since the proposed circles would share the two diagonal endpoints and $O$, forcing the four actual points onto one circle.

Both triangle orderings use the same length palettes $D_h,D_k,D_{h+k}$. For each fixed shape of a noncyclic triangle the viewing-angle argument below bounds the possible first vertices by 24. Thus the number for this $(h,k)$ is at most $\min(m,48D_hD_kD_{h+k})$. Using $\min(m,z)\le m^{1/3}z^{2/3}$ and Hölder,
$$
\begin{aligned}
\sum_{h,k}(D_hD_kD_{h+k})^{2/3}
&=\sum_{h,k}(D_hD_k)^{1/3}(D_hD_{h+k})^{1/3}(D_kD_{h+k})^{1/3}\\
&\le S^2.
\end{aligned}
$$
Indeed each of the three pairwise sums after applying Hölder equals $S^2$ over the entire circle group (or is bounded by $S^2$ when restricted to common finite support). Therefore $m^4/(S+1)\le O(m^2)+O(m^{1/3}S^2)$. Since $S\ge m-1$, this yields the stated power bound. If each distance is attached to at most $B$ angular differences, the number of distances is consequently $\gg n^{11/9}/B$.

## Qualitative proof via progressions

Fix any observation point $O$. For distinct points $P,Q\ne O$, consider $(h(P,Q),|P-Q|)$ where $h(P,Q)=\arg(Q-O)-\arg(P-O)$ in $\mathbb R/2\pi\mathbb Z$. Uniformly in $O$, the number of these distinct ordered pairs divided by the number of points tends to infinity.

Discard $O$ if present and keep one point per polar ray. At least $(n-1)/2$ points remain. Write $A$ for their angles, $m=|A|$, and $D_h$ for the number of distinct Euclidean distances at angular difference $h$.

Suppose that $\sum_hD_h\le Cm$ with $C$ fixed. The lift of $A$ to $[0,2\pi)$ has difference set of size at most $2Cm+1$. Each difference modulo $2\pi$ lifts to at most two actual differences. Consequently the lift contains $\gg_C m^2$ ordered nonconstant four-term arithmetic progressions. One proof first models the finite real set in the integers using a large-base encoding of a basis of the finitely generated subgroup it spans. This preserves the finitely many additive relations needed. Ruzsa's triangle inequality and the Plünnecke inequalities bound the higher sum-difference sets by $O_C(m)$. Ruzsa's modeling lemma places a positive fraction of the lifted set, by a Freiman isomorphism of order at least two, into a cyclic group of prime order $O_C(m)$. Apply the four-term Szemerédi theorem with Varnavides averaging there. A four-term progression is specified by two equations between two-term sums, so its pullback is still a progression. See [Green's notes, Proposition 5.3.1](https://people.maths.ox.ac.uk/greenbj/papers/additive-combinatorics.pdf).

For fixed $M$ there are at most $Cm/M$ angles $h$ with $D_h>M$. Doubling on the circle has fibers of size two. Thus at most $3Cm/M$ steps satisfy $D_h>M$ or $D_{2h}>M$. Each step participates in at most $m$ ordered progressions. Steps of additive order at most four similarly cost $O(m)$ progressions. Choose $M$ sufficiently large in terms of $C$, retaining $\gg_C m^2$ progressions.

Fix a surviving step $h$. An ordered triple of angles $a,a+h,a+2h$ has three Euclidean side lengths drawn from palettes of sizes $D_h,D_h,D_{2h}$. Fix an ordered representative $X,Y,Z$ for one list of side lengths. The image $U$ of $O$ under an isometry taking the original ordered triangle to this representative satisfies fixed unsigned viewing angles $\angle XUY$ and $\angle XUZ$. These are nondegenerate by the exclusions on $h$. Each condition places $U$ on at most two circles through the corresponding chord endpoints. A circle common to the two families is the circumcircle of $X,Y,Z$. Away from this circumcircle there are at most eight possible $U$. Hence among triples not concyclic with $O$, their first radius $|P-O|=|X-U|$ takes at most eight values for that triangle shape. At most three input points lie at each radius. Thus the count of such ordered triples of this step is at most $24D_h^2 D_{2h}$.

The two overlapping triples of a four-term progression cannot both be concyclic with $O$. Their circles would share $O$ and the two middle points, three distinct noncollinear points, forcing all four input points onto one circle. A particular triple can occur at either end of at most two progressions of the given step. There are at most $48M^3$ surviving four-term progressions of this step. With at most $Cm$ steps, this contradicts the quadratic count as $m\to\infty$.

## Perturbations of regular polygons

Let $P_j=r_j\exp(2\pi i j/n)$ be in the same general position and suppose $(1-\delta)R\le r_j\le(1+\delta)R$ with $r_j>0$. Write $L_d$ for the number of distances between points $P_j,P_{j+d}$, with indices modulo $n$. For each integer step $n/12\le d\le n/8$, the preceding triangle argument applies to the $n$ cyclic four-term progressions of this step, giving

$$L_d^2 L_{2d}\ge n/48.$$

Thus $\sum_{q\in[n/12,n/4]}L_q\gg n^{4/3}$. Every actual chord of step $q$ differs from $2R\sin(\pi q/n)$ by at most $2\delta R$. The ideal chord increments on this range are $\gg R/n$, so each actual length occurs at $O(1+n\delta)$ steps. Writing $D$ for the total number of distances gives

$$D\gg\frac{n^{4/3}}{1+n\delta}.$$

In particular, $\delta=o(n^{-2/3})$ forces $D/n\to\infty$. The joint-count theorem also excludes arbitrary angular sets when the intervals surrounding their ideal chord lengths have bounded overlap after the perturbation. Neither bound addresses unconstrained changes in the radii.
