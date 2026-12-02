# Shuffle criterion for Erdős problem 195

Internal research notes, 2 December 2026. The general choice of the two half-orders remains open.

## Criterion

Split the integers into the nonnegative and negative halves. Fix an exhaustive enumeration of each half, with the order on each half given by position in that enumeration. Assume both enumerations avoid arithmetic progressions of four terms in occurrence order. Both signs of common difference count.

For each four-term progression crossing zero, read its terms in either arithmetic direction. It consists of one block of one sign followed by one block of the other sign. If the ranks within both blocks strictly increase, draw an arrow from the first term of the second block to the last term of the first block. This arrow records the comparison needed to break that particular ordered progression. Include the successor arrows along each of the given half-orders.

**Theorem.** The following are equivalent.

1. There is an exhaustive enumeration of the integers, preserving the two prescribed orders, which avoids ordered four-term arithmetic progressions.
2. There is no pair of crossing arrows $p \to n$ and $n' \to p'$ for which $n \le_- n'$ and $p' \le_+ p$, where the signs indicate the two given within-half orders.
3. For every $N$, the restricted orders on $[-N,N-1]$ admit a shuffle avoiding all four-term progressions lying in that interval.

Here each half-order is fixed across all $N$. This quantifier matters if the orders are chosen through a sequence of computer searches.

**Proof.** A shuffle respects every crossing arrow exactly when it avoids all crossing progressions. For a progression whose within-block comparisons hold, respecting the arrow reverses the one remaining comparison. A progression whose within-block comparison fails is absent from every shuffle.

Condition 2 characterizes acyclicity. A forbidden pair closes a cycle along the two chains, allowing equality at either end. Conversely, a cycle must cross both ways. Among its positive-to-negative crossings, choose the source $p$ with largest positive rank. Follow its arrow to $n$, then the negative chain to the next return crossing $n'\to p'$. We have $n\le_- n'$. The next positive-to-negative crossing has source at or after $p'$ and no later than $p$ by maximality. Thus $p'\le_+p$.

To prove that the acyclic order can be enumerated, first observe that every vertex has an outgoing crossing arrow. At $p\ge0$, the ranks of $p+2^j$ tend to infinity, because those vertices are distinct and the half-order is an enumeration. Infinitely many indices $j$ satisfy $\mathrm{rank}(p+2^j)<\mathrm{rank}(p+2^{j+1})$, since an eventually strictly decreasing sequence of natural numbers cannot exist. Choose such a $j$ with $d=2^j>p$ and both ranks greater than the rank of $p$. The progression $(p-d,p,p+d,p+2d)$ gives the required arrow $p\to p-d$. For $p<0$ use $d=-2^j$, with $p-d\ge0$, and the same argument on the negative half.

Now fix any vertex $p$ and one outgoing crossing arrow $p\to n$. In the acyclic graph, every same-sign strict ancestor of $p$ has smaller rank than $p$. Every opposite-sign ancestor of $p$ has smaller rank on that half than $n$, because there is a path from the ancestor through $p$ to $n$. Both rank bounds are finite. Thus the entire predecessor set of every vertex is finite. Request integers successively in the order $0,-1,1,-2,2,\ldots$. At each step append the unlisted ancestor closure and requested vertex in a finite topological order. Each vertex is listed once, and the resulting enumeration respects all arrows. This proves 2 implies 1. Restriction proves 1 implies 3. A pair forbidden by 2 comes from two specific four-term progressions and finitely many vertices, all of which belong to some finite interval. Their required comparisons are impossible in any shuffle of its restrictions. Thus 3 implies 2.

## Checked obstructions

Let $H$ be Ho's nonnegative-integer permutation. Taking $x$ on the positive side in $H$-order and $-1-x$ on the negative side in the same $H$-order fails already on $[-3,2]$. Both halves put normalized values $0,1,2$ in that relative order. The progression $(-1,0,1,2)$ forces $0$ before $-1$. The progression $(0,-1,-2,-3)$ forces $-1$ before $0$.

We also sampled other half-orders using Ho's public extension routine. Each finite safe word used in these tests extends to an exhaustive four-free order on the natural numbers by Ho's theorem. The obstruction needs only the displayed relative ranks. [Ho's construction and implementation](https://github.com/boonsuan/4ap)

* In one scan the initial safe word was the reverse-binary listing of a seed $T$, specified by the nonzero bits of an integer mask from 0 through 79. Each half was extended successively to contain $[0,3]$, $[0,7]$, and $[0,49]$. Among 40 distinct induced half-rank profiles, all 820 unordered pairs had an obstruction in $[-50,49]$.
* In the shifted experiment the initial masks ranged from 0 through 69. The three coverage bounds were $[0,3]$, $[0,7]$, and $[0,369]$. For a parameter triple $(m,d,b)$ use seed mask $m$ and read the induced order on $d j+b$ for $j\ge0$ as an order on $j$. Negative-side values are labelled $-1-j$. In 6,000 parameter draws (Python Random seed 42, $1\le d\le6$, $0\le b<70$), retain rank profiles exhibiting an internal ordered triple in either direction on $[0,49]$ and deduplicate there. This produced 200 profiles. In 2,500 random pair draws with replacement, 2,467 had an opposing-arrow obstruction in $[-50,49]$. Of the remaining 33, 6 still had none in the available ranks on $[-100,99]$ and 3 remained at $[-180,179]$. These same 3 had no detected obstruction among available ranks through $[-9000,8999]$. Missing ranks were skipped. For each of the three pairs, extend each half to its first missing projected index below 9,000, if present. After extending, each pair admits the explicit obstruction below. Thus all of the sampled pairs are excluded for this extension schedule. Upper bounds on the search window do not imply the full condition 2 for any pair.

| Positive parameters | Negative parameters | Two progressions in their relevant orientations | Incompatible comparisons |
| --- | --- | --- | --- |
| $(59,4,7)$ | $(19,4,1)$ | $(-3,3,9,15)$ and $(3,-509,-1021,-1533)$ | $3$ before $-3$, $-509$ before $3$, but $-3$ precedes $-509$ on its half. |
| $(29,6,2)$ | $(29,6,2)$ | $(-44,-22,0,22)$ and $(0,-62,-124,-186)$ | $0$ before $-22$, $-62$ before $0$, but $-22$ precedes $-62$. |
| $(7,6,1)$ | $(29,6,7)$ | $(-176,208,592,976)$ and $(944,304,-336,-976)$ | $208$ before $-176$, $-336$ before $304$, but $304$ precedes $208$ and $-176$ precedes $-336$. |

Each certificate was checked by generating the two halves separately, verifying the four-term arithmetic progressions and their within-sign comparisons, and checking the opposing arrows and the ranks connecting them. The compact ranks in the checker are ranks among the available projected indices at most 8,999, which preserve every comparison used.

The script `shuffle_obstructions.py` in this folder replays the three certificates using the existing `four_ap.py`. Its inputs and output are local. No claim about arbitrary 4AP-free half-orders follows from these finite obstructions.