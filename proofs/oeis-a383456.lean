import OMAStatements.S_oeis_a383456
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Column one of the Geode Bi-Tri array

The defining recurrence gives G[n,1] = C[n+1,1] - C[n+2,0], where C
denotes the hyper-Catalan coefficient. Cancelling factorials in this
difference proves the binomial formula without assuming the full formula
for G. The general closed form is Rubine's Theorem 9 (arXiv:2507.04552).

Sources: https://oeis.org/A383456 and https://oeis.org/A383453.
Credit: @Solitude1312
-/

open OMA.S_oeis_a383456

theorem OMA.solution : type_of% @OMA.S_oeis_a383456.main := by
  intro n
  have hcol : geodeColumn 1 n =
      ((2 * n + 5).factorial : ℚ) /
        (((n + 4).factorial : ℚ) * (n + 1).factorial) -
      ((2 * n + 4).factorial : ℚ) /
        (((n + 3).factorial : ℚ) * (n + 2).factorial) := by
    simp only [geodeColumn, hyperCoeff,
      show 2 * (n + 1) + 3 * 1 = 2 * n + 5 by omega,
      show 1 + (n + 1) + 2 * 1 = n + 4 by omega,
      show 2 * (n + 1 + 1) + 3 * 0 = 2 * n + 4 by omega,
      show 1 + (n + 1 + 1) + 2 * 0 = n + 3 by omega,
      Nat.zero_add, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one]
  rw [hcol, Nat.cast_choose ℚ (by omega : n ≤ 2 * n + 4), show 2 * n + 4 - n = n + 4 by omega]
  simp only [Nat.factorial_succ (2 * n + 4), Nat.factorial_succ (n + 3),
    Nat.factorial_succ (n + 1), Nat.factorial_succ n, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  have h0 : (n.factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((n + 3).factorial : ℚ) ≠ 0 := by positivity
  field_simp
  ring
