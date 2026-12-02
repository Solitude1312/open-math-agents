# Ho's canonical order and two colours

Problem 197 allows a separate order for each colour, equivalently an arbitrary common interleaving. Consider specifically the zero-based infinite order in Boon Suan Ho, [A 4AP-free permutation of the positive integers](https://arxiv.org/abs/2609.12780). Translating all values by one gives the paper's positive convention. Ho's reference code was checked at commit `bfb90cbe1193b4c445cd101865512abc5f8dc8ee`.

The following 24 distinct odd values occur in this order at stage 17.

    1, 9, 149, 173, 73, 41, 89, 33, 17, 189, 205, 229, 121, 153,
    297, 169, 105, 233, 201, 177, 369, 337, 289, 449

Every two-colouring of this word has a monochromatic AP subsequence of length three. There are 29 triples of positions in increasing order whose values satisfy a+c=2b. For each such triple the absence of a monochromatic AP forces opposite colours on the third vertex whenever the colours on the other two coincide. Branching on a free vertex and applying this rule exhausts the possibilities. The standard-library Lean 4.33.1 file `PositiveOrder197.lean` contains the actual case splits and a kernel proof for the literal word and arbitrary colouring of natural numbers. The axioms reported are propext, Classical.choice and Quot.sound. An earlier witness of length 51 is checked by `FiniteOrder197.lean`.

The occurrence in Ho's stage is a separate computational verification. `color197.py --positive` computes ranks and independently reads back every value through the author's compact implementation. `check_ho_subsequence.py` instead recurses directly on the original extension formula, computing suffix maxima and the subsequence restricted to a set of wanted values. At each internal node it appends the odd suffix before the even suffix. At a leaf it restricts the target to the wanted values and sorts by low binary digits first. This second implementation needs only the explicit 354 entries of stage 16. Both procedures give the displayed order. The occurrence check is not part of the Lean theorem for the word.

The even projection of the order is isomorphic to the entire order under division by two. At finite stages, retaining the evens of stage n and halving gives exactly stage floor((n+1)/2). See `HoProjectionAudit.lean` and the order transfer in `HoTransfer.lean`. Both were recompiled in the pinned Ho project. Consequently, if W denotes the 24 values above with their inherited order, every 2^k W occurs in the same relative order. These supports are pairwise disjoint because every element of W is odd. Every two-colouring therefore has infinitely many vertex-disjoint monochromatic triples (the common colour can vary between triples). Among values at most N there are at least 1+floor(log2(N/449)) such triples when N≥449. Finite deletions and arbitrary changes to the positions of finitely many entries leave infinitely many of these obstructions intact.

This excludes the fixed canonical order and its finite modifications as witnesses for #197. It leaves other interleavings open. [Original question](https://www.erdosproblems.com/197), [Peng's density-one approximation](https://hexagonmath.org/2612.00104v1).
