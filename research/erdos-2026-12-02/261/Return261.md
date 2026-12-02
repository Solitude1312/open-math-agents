# The rational target 1 in the continuum question of Erdős 261

For binary digits b_i let R_n=2^n(1−Σ_{i≤n} b_i i/2^i), with R_0=1. The remaining capacity is n+2 in the same units. A valid path has 0≤R_n≤n+2, and conversely any infinite path inside those bounds represents 1 since (n+2)/2^n tends to zero. The extremes force an all-zero or all-one tail. Those paths form a countable set. Each path that remains strictly inside has infinitely many ones and infinitely many zeros: an eventually constant valid tail would already have reached its respective extreme.

There is one reference interior path. Put r_0=1, and define r_n as 2r_(n−1) if 2r_(n−1)≤n and as 2r_(n−1)−n otherwise. Then 1≤r_n≤n for n≥1. At level n each interior prefix has residual r_n or n+2−r_n. To see the induction, start with the reference residual. Its two candidates are 2r_(n−1) and 2r_(n−1)−n. If both are strictly between 0 and n+2, integrality forces 2r_(n−1)=n+1, giving 1 and n+1. Otherwise the one interior candidate is the reference value. Complementing all subsequent choices exchanges R_n with n+2−R_n, so exactly the same branching rule holds at the reflected parent. At a genuine split the two digit choices are distinct even if their futures later reach the same residual.

Consequently, for H={n≥1:r_n=1}, the number of interior paths is exactly 2^|H|, since there are two free choices at each member of H and one at every other time. Hence the rational number 1 has continuum many increasing-subset representations if and only if H is infinite. The countable collection of boundary paths cannot change that equivalence.

This is the orbit OEIS A079878, and H is exactly OEIS A064456. The OEIS record lists 17 visits and gives a lower bound for the next; it does not establish infinitude. Return261.cs independently recomputed the first fourteen up to 4·10^9. The local computation alone implies at least 16384 distinct nonterminating representations of the fixed rational 1. The 17 published terms would give at least 131072 by the same argument. These are not new sequence terms, nor a full solution of Erdős 261.

Primary references:

- https://www.cecm.sfu.ca/~pborwein/PAPERS/P46.pdf (Borwein and Loring, including the greedy and branching descriptions)
- https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A064/A064456.seq
- https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A079/A079878.seq

An eventual periodicity check: a nonconstant periodic tail of least period k cannot represent a dyadic rational. For a period with digits d_i put D=2^k−1, B=Σd_i2^(k−i), C=Σ i d_i2^(k−i). At a period boundary N the residual equals NB/D+C/D+kB/D². For a dyadic represented value choose N after the last ordinary binary digit, so this residual is integral. Then D|kB, or Q=D/gcd(D,B) divides k. The ordinary binary value B/D has least period ord_Q(2)=k, but ord_Q(2)≤φ(Q)<Q when Q>1. This contradicts Q|k. Constant tails are the separate endpoint case. Excluding periodic tails still leaves aperiodic orbits with only finitely many genuine splits.
