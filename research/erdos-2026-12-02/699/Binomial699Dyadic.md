# Local research notes on Erdős 699

For an admissible triple $(n,3,j)$, call it bad if the binomial coefficients share no odd prime. The reductions below exclude infinite families of proposed counterexamples. They leave the original universal statement open.

## Transfer to two fibers

If an odd prime power $p^e$ divides $n-r$ with $r=0,1,2$, then $p$ divides the binomial coefficient $B=n(n-1)(n-2)/6$, except possibly when $p=3$ and $v_3(n-r)=1$. At a bad triple, Lucas's theorem shows that the lowest $e$ base-$p$ digits of $j$ form a subvector of those of $r$. Thus $p^e$ divides $j-s$ for some $0\le s\le r$. Write $U_r(Z)=\prod_{s=0}^r(Z-s)$. We obtain

$$
(n-r)_{\mathrm{odd}}\mid 3U_r(j) \qquad(r=0,1,2).
$$

If $n$ is odd and $v_3(n)\ne1$ then $n\mid j$, impossible. Otherwise $j=n/3$. In this case $n-2$ is odd and coprime to $3$, so $n-2\mid j(j-1)(j-2)$. Reducing $27j(j-1)(j-2)$ modulo $n-2$ gives $8$, also impossible for $j>3$. For $4\mid n$, which holds on all sufficiently large rows of any $C2^t$ family, we have

$$
n-1\mid 3U_1(j),\qquad n-2\mid 6U_2(j).
$$

For even $n$, write $j/n=A/Q$ in lowest terms. The first transfer implies $Q\mid 3\cdot 2^{v_2(n)}$. The second, reducing $Q^2j(j-1)$ modulo $n-1$, yields $n-1\mid 3A(A-Q)$. Therefore $n-1\le 3Q^2/4$ and an unbounded sequence of bad rows must satisfy $2^{v_2(n)}\gg\sqrt n$.

## Rational-function columns on pure power rows

Fix positive integers $C,d$. Put $x=2^t$ and $N(X)=CX^d$. For fixed $J\in\mathbb Q(X)$, only finitely many bad triples $(N(x),3,J(x))$ exist.

If infinitely many specializations of $J$ are integral, divide to obtain a rational polynomial plus a proper rational function tending to zero. The polynomial's values have bounded denominator. The remainder must vanish for all sufficiently large integral specializations and so vanishes identically. The size bound on $j$ gives $\deg J\le d$. By the two integer divisibilities above, polynomial division after clearing constant denominators gives

$$
N-1\mid U_1(J),\qquad N-2\mid U_2(J)\quad\text{in }\mathbb Q[X].
$$

Indeed the integer remainder has degree lower than that of the divisor and must be zero at all sufficiently large specializations. For each $r=1,2$ and every $d$th root of unity $\zeta$, the value $J(R_r\zeta)$ belongs to $\{0,\ldots,r\}$, with $R_r=(r/C)^{1/d}$. Reality of these grid values identifies their conjugate discrete Fourier coefficients. If $J=\sum j_kX^k$, then

$$
j_kR_r^k=j_{d-k}R_r^{d-k}\quad(0<k<d).
$$

The two radii differ. Thus every internal coefficient vanishes except possibly $j_{d/2}$ for even $d$. In that case the difference between the two grid values is $2j_{d/2}R_r^{d/2}$, an integer for each radius. Their ratio would be $\sqrt 2$ if the coefficient were nonzero. Consequently $J=aN+b$, with $a=J|_{N=2}-J|_{N=1}\in\mathbb Z$. A nonconstant admissible column requires $0<a\le1/2$. A constant column is impossible on unbounded rows since $n-1\mid3j(j-1)$.

## Columns of bounded binary weight on power rows

Fix positive integers $C,K$. Among triples $(C2^t,3,j)$ in which $j$ is a sum of at most $K$ powers of two, only finitely many can be bad.

Use the S-unit gcd theorem for coprime polynomials outside a finite union of translates of proper subtori, with the gcd measured outside $S$. See Theorem 1.13 in [Levin and Wang](https://doi.org/10.1515/crelle-2019-0033). Multiplication by a Laurent monomial leaves the outside-S gcd unchanged on S-unit points.

Suppose instead there are infinitely many bad rows. Pass to a fixed number $k\le K$ of summands and form points

$$
(2^t,2^{b_1},\dots,2^{b_k}),\qquad j=\sum_h 2^{b_h},\qquad 0\le b_h\le t+O(1).
$$

Take a translate of a subtorus of least dimension containing infinitely many such points. Parametrize it using one of those points as translate and an integral basis of its character lattice. The parameter coordinates are rational powers of 2 with integral exponents since they are Laurent monomials of the original coordinates divided by those of the chosen point. Every parameter has logarithmic height $O(t)$. A change of integral basis expresses the row as $n=C' z_1^d$ with fixed positive rational $C'$ and fixed positive integer $d$. The row character is nonconstant since the row tends to infinity. In particular the positive $z_1$ tend to infinity as powers of 2.

Write $J(\mathbf z)$ for the column on this torus. Fix $r=1,2$. If an irreducible factor $H\in\mathbb Q[z_1]$ of $C'z_1^d-r$ does not divide $U_r(J)$, apply the cited theorem on this minimal torus to those coprime Laurent polynomials. After clearing constants the outside-S gcd of their values has logarithm at least $(\deg H/d)t\log 2-O(1)$. This follows from $n-r\mid 6U_r(j)$, the bounded fixed denominators, $H(0)\ne0$, and $z_1$ growing through positive powers of 2. One can take $S=\{2,\infty\}$ and absorb the fixed rational normalizing factors in an additive constant. The theorem makes the gcd logarithm at most $\epsilon O(t)$ away from finitely many proper translates. By minimality each such translate contains only finitely many of the points under consideration, giving a contradiction for sufficiently small $\epsilon$. Hence every factor divides $U_r(J)$. The row polynomial is squarefree, so the full divisibility holds.

Set $z_1=(1/C')^{1/d}>0$. Since the Laurent ring in the other coordinates is a domain, the first divisibility shows that $J$ specializes to the constant 0 or 1. Its expression is a sum of positive constants times Laurent monomials. Every exponent of the other coordinates must therefore be zero in each summand. Thus each summand is a positive constant times an integral power of $z_1$. The original archimedean bounds place each such power between 0 and $d$ inclusive. The preceding two-radius argument gives the desired contradiction.

The same proof handles columns representable by a bounded number of signed powers with each term between 1 and $O(n)$. Group terms with the same exponent vector off the $z_1$ coordinate. The $z_1$-exponent span of each group is at most $d$, by dividing the largest and smallest original terms. Every nonconstant group must vanish at both full fibers. Its coefficient in $z_1$ is divisible as a Laurent polynomial by the product of the two distinct fiber polynomials of degree $2d$, hence is zero. The constant group again has exponents from 0 to $d$.

## A separate restriction on polynomial rows

Suppose that $n=P(2^t), j=J(2^t)$ are positive integer specializations with $P,J\in\mathbb Q[X]$, $\deg P=d\ge 1$, and that infinitely many are bad. The two-adic bound above forces $P(0)=0$. Write $P=X^kL$ with $L(0)\ne 0$. The odd part of $P(2^t)$ is a fixed rational multiple of $L(2^t)$ for large $t$, by bounded valuations of $L(2^t)$. Hence the first transfer forces $L\mid J$ by specialization and polynomial division. The other two fibers satisfy $P-r\mid U_r(J)$.

Let $\lambda=\operatorname{lc}_d(J)/\operatorname{lc}(P)$, allowing $\lambda=0$, and write $R=J-\lambda P$. On any fiber $P=s$ the mean of $J$ over all $d$ roots with multiplicity is affine in $s$ with slope $\lambda$. The variance, defined as the mean squared deviation without conjugation, is affine in $s$ as well. Newton sums give the first fact since $\deg R<d$, and the second since $\deg R^2<2d$. On the fibers 0,1,2 all these deviations are real. The labels at 0 are 0 on the nonzero roots and $B=J(0)$ on the root 0 with multiplicity $k$.

Let $u,w$ be the sums of the labels on fibers 1 and 2, and $w_2$ the sum of squared labels on fiber 2. Set $M=2u-w=kB$. Affinity of the variance gives

$$
dM^2=k\bigl[d(2u-w_2)+2(w-u)^2\bigr],\qquad w-u=d\lambda.
$$

In particular $d\mid 2k(w-u)^2$. If $d$ is an odd prime and $\lambda>0$, then $d\mid k$ and $P=CX^d$, already excluded. If $\lambda=0$, the divisibility by itself gives no conclusion. Similarly an odd composite $d$ is excluded whenever $w-u$ is coprime to $d$. These last exclusions specify the additional leading-coefficient condition explicitly.
