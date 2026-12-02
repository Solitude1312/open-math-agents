# Two prime pools in Erdős 467

Let $X$ bound the available prime moduli. Both colors must cover the same interval. The full problem asks for the positive integers below $X$, for every sufficiently large $X$.

## A constructive shorter interval

Write $L_2=\log\log X$, $L_3=\log\log\log X$. For each fixed $0<c<e^\gamma$ and all sufficiently large $X$, disjoint red and blue prime pools, with one residue per selected prime, cover the integers from 1 to
$$Y=\left\lfloor cX L_3/L_2\right\rfloor$$
in both colors.

Choose $\eta>0$ so that $c(1+\eta)e^{-\gamma}<1$. Set $u=(1+\eta)L_2/L_3$ and $z=Y^{1/u}$. Every prime between $z$ and $Y$ is red with its zero residue. The number missed by red is $\Psi(Y,z)\le Y\exp(-(1+o(1))u\log u)=o(X/\log X)$. The usual uniform estimate $\Psi(Y,z)\sim Y\rho(u)$ applies here, since $\log z$ is much larger than every fixed power of $\log\log Y$. See [Hildebrand, JNT 22 (1986)](https://doi.org/10.1016/0022-314X(86)90013-2).

Color every prime at most $z$ blue and select each residue uniformly and independently. The expected number missed in blue is
$$Y\prod_{p\le z}(1-1/p)=(c(1+\eta)e^{-\gamma}+o(1))X/\log X.$$
Fix a realization with at most this many omissions. The interval $(Y,X]$ contains $(1+o(1))X/\log X$ primes. Assign each omission in each color a fresh prime in that interval, with the required residue. Positions missed in both colors receive two different repair primes. Unused primes may be put in either pool.

## Why two applications of long-gap sieve theorems do not suffice

The corrected [Ford–Konyagin–Maynard–Pomerance–Tao theorem](https://arxiv.org/abs/1802.07604) assumes a one-dimensional sieving system. For the disjoint one-residue prime pools the two Mertens products multiply to the product over all primes, of order $1/\log X$. They cannot both have order $1/\log X$.

The large-almost-prime-gap construction for problem 1139 may repair positions with prime factors exceeding the prime budget in 467. In Eberwein's formalized short-translates route the final repair factors exceed the sixth power of the small-prime cutoff. Two distinct prime factors of a translated integer, even within budget, would still need a global bicoloring of all supports.

## A protected odd cycle in the double-cover construction

This observation assumes the matching and degree bounds in the [working manuscript for 689](https://www.ulam.ai/research/erdos689.pdf). It explains why a black-box recoloring of its output cannot work in general; it does not preclude choosing a different output when solving 467.

In its preliminary cover choose each finite auxiliary residue $b_s\ne0$ to avoid $70,110,154$ modulo $s$. This is possible since the auxiliary primes are all greater than $J>100$. The robust-prime density calculation holds for every such fixed selection. The three even integers are initially hit precisely by the pairs $\{5,7\},\{5,11\},\{7,11\}$. The residue at 2 is odd, and all unused nonauxiliary primes have zero residue. Preserve these hits during the later switches.

For a proposed matching edge $(A,B,P)$ from that manuscript, the assigned residue is $2A\bmod P$, with $B=A\pm P$ and $P>\tau n$. Delete any edge hitting one of the protected integers $g$. Its target $2A$ was initially deficient, so $2A\ne g$. For each $A,g$ only $O_\tau(1)$ primes $P>\tau n$ divide $|2A-g|\le n+154$; each $P$ determines at most two possible $B$. This discards $O_\tau(n)$ edges, negligible against the edge count of order $n^2/\log^3 n$. The maximal degree cannot increase, so the original greedy matching savings survive. For the individual repairs, a deficient target $m$ is distinct from all three protected points. Avoid the $O_\tau(1)$ primes dividing a difference $m-g$, in addition to the manuscript's prior avoidances. The stated surplus of order $n/\log n$ is sufficient.

The final covering is still twofold, but its three two-element supports require three pairwise different colors on primes $5,7,11$. This is impossible with two colors.

## Obstruction to fixed character and Frobenius recipes

In a finite group $G$ acting transitively on a finite root set $\Omega$, let $H_v<G_v$ be a conjugacy-compatible choice of a proper subgroup in each stabilizer. Consider a recipe that must make all residue roots $v$ with $g\in G_v\setminus H_v$ available for Frobenius element $g$. Write $f(g)$ for their count. Double counting gives
$$|G|^{-1}\sum_{g\in G} f(g)=1-\frac{1}{[G_v:H_v]}\ge\frac12.$$
For two such recipes, pass to a common finite Galois group. At the identity both functions are zero. If their total root demand were at most one at every element, its average would be strictly less than one, contradicting the two lower bounds. Chebotarev gives positive density to each conflicting conjugacy class when this is applied to a fixed system of number fields. The calculation addresses recipes requiring every root prescribed by a stabilizer-complement criterion.
