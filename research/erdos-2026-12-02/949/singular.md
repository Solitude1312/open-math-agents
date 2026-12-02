# Consequences and the unresolved cardinal case

Write κ for the cardinality of the real numbers. For a sum-free set S call A admissible if all elements of A and all sums of two, with repetition allowed, are outside S.

## An unconditional supremum

For each infinite λ strictly below κ there is an admissible A of size at least λ. When κ is regular the regular-cardinal theorem gives size κ directly. When κ is singular the successor λ⁺ is a regular uncountable cardinal strictly below κ. A Hamel basis of the real numbers over the rationals has cardinality κ. Take the rational span W of λ⁺ basis elements. It has cardinality λ⁺, and the regular-cardinal theorem for W and S intersected with W provides the claimed A. All its sums still belong to W.

Consequently the supremum of the cardinalities attained by admissible sets equals κ in ZFC. At singular κ the supremum need not be attained merely because all smaller cardinals are attained.

## Combining independent sets at a singular cardinal

Think of the allowed singletons as vertices, and put an edge between two distinct vertices when their sum is red. Let κ be singular of cofinality μ and T a subset of its vertices of size κ containing independent sets of unbounded cardinalities below κ. Assume each induced neighborhood N(x) in T has an upper bound strictly below κ on its independent-set cardinalities. Then T has an independent set of size κ.

Choose an increasing cofinal sequence of infinite cardinals of length μ. For each x choose an element of this sequence bounding the independent sets in N(x). Construct μ successive independent blocks with increasing sizes cofinal in κ. At step i the earlier blocks have bounded total size, because i<μ. Maintain that the bounds attached to vertices in each block are uniformly bounded below κ. There is then a common bound below κ for all earlier vertices. Take a new independent block of regular cardinality λ below κ greater than μ, both earlier bounds and the current requested size. This is possible by unboundedness, passage to subsets, and the fact that a singular cardinal is a limit cardinal. Every earlier vertex has fewer than λ neighbors in the new block by its independence, so deleting their union removes fewer than λ points. Delete earlier vertices as well. The μ possible neighborhood bounds split the remaining block of size λ into μ classes. Regularity of λ gives a class of size λ. Retain that class. At the end all retained blocks together are independent and have size κ.

Thus a hypothetical singular counterexample would have eligible vertices with neighborhoods that themselves support independent cardinalities unbounded below κ. This argument can be iterated in a common red neighborhood. Establishing the local hypotheses on a family large enough for this lemma remains a missing step.

## A sparse sufficient condition

Suppose |S|=κ and for each r=2,3,4,5 there is a cardinal μᵣ<κ such that every set of the form {x∈S : rx+h∈S}, for h any real, has size at most μᵣ. Each x∈S has an r among 2,3,4,5 for which rx and 2rx are blue. Otherwise color the indices 1 through 5 by whether ix is red, with the second color forcing 2ix red; Schur's elementary two-color theorem contradicts sum-freeness. Some one r works for κ choices of x because the list of choices is finite. Each eligible rx has at most μᵣ forbidden neighbors among these choices, applying the bound at h=rx. A recursion of length κ with this fixed degree bound gives an admissible set of size κ, with no regularity assumption. Unbounded section sizes and general singular κ are still open in this investigation.
