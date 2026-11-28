import OMAStatements.S_oeis_a355448
import Mathlib.Tactic.NormNum

/-!
# A355448 is the absolute value of A307424

This formalizes R. J. Mathar's 7 February 2023 argument in A355448.
The square of a prime power of exponent e contributes 2e+1 to the
divisor count. This factor is coprime to 6 exactly when the local
coefficient of A307424 is nonzero.

Sources: https://oeis.org/A355448 and https://oeis.org/A307424.
Credit: @Solitude1312
-/

open OMA.S_oeis_a355448

namespace OMA.SquareDivisorCount

private lemma local_coprime (e : ℕ) :
    (2 * e + 1).Coprime 6 ↔ e % 3 ≠ 1 := by
  rw [show 6 = 2 * 3 by decide, Nat.coprime_mul_iff_right, Nat.coprime_two_right]
  have ho : Odd (2 * e + 1) := ⟨e, rfl⟩
  rw [and_iff_right ho, Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
  omega

private lemma local_abs (e : ℕ) :
    (primePowerValue e).natAbs = if e % 3 ≠ 1 then 1 else 0 := by
  unfold primePowerValue
  split_ifs <;> norm_num at * <;> omega

private lemma compare_products (S : Finset ℕ) (e : ℕ → ℕ) :
    (if (∏ p ∈ S, (2 * e p + 1)).Coprime 6 then 1 else 0) =
      (∏ p ∈ S, primePowerValue (e p)).natAbs := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Int.natAbs_mul, local_abs, ← ih]
    simp only [Nat.coprime_mul_iff_left, local_coprime]
    by_cases he : e p % 3 = 1 <;>
      by_cases hc : (∏ q ∈ S, (2 * e q + 1)).Coprime 6 <;> simp [he, hc]

end OMA.SquareDivisorCount

theorem OMA.solution : type_of% @OMA.S_oeis_a355448.main := by
  intro n hn
  rw [Nat.card_divisors (pow_ne_zero 2 (by omega : n ≠ 0)),
    Nat.primeFactors_pow n (by decide : 2 ≠ 0)]
  simpa [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, a307424] using
    OMA.SquareDivisorCount.compare_products n.primeFactors (fun p => n.factorization p)
