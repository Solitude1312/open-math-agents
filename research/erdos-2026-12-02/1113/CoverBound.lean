import Mathlib

/-! A finite covering by residue classes. If every class containing zero has
a period divisible by the prime q, there are at least q such periods. -/

namespace SierpinskiCoverBound

theorem prime_le_number_of_periods
    {ι : Type*} [Fintype ι] (d r : ι → ℕ) {q : ℕ} (hq : q.Prime)
    (cover : ∀ n : ℕ, ∃ i, n ≡ r i [MOD d i])
    (at_zero : ∀ i, 0 ≡ r i [MOD d i] → q ∣ d i) :
    q ≤ (Finset.univ.filter (fun i ↦ q ∣ d i)).card := by
  classical
  let other := Finset.univ.filter (fun i ↦ ¬ q ∣ d i)
  let step := ∏ i ∈ other, d i
  have cop : q.Coprime step := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    exact hq.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hi).2
  choose pick hpick using fun j : Fin q ↦ cover (step * j.val)
  have good (j : Fin q) : q ∣ d (pick j) := by
    by_contra h
    have hm : pick j ∈ other := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have hd : d (pick j) ∣ step := Finset.dvd_prod_of_mem d hm
    exact h (at_zero _ ((dvd_mul_of_dvd_left hd j.val).zero_modEq_nat.trans (hpick j)))
  let f (j : Fin q) : ↥(Finset.univ.filter (fun i ↦ q ∣ d i)) :=
    ⟨pick j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,good j⟩⟩
  have inj : Function.Injective f := by
    intro a b hab
    have eqp : pick a = pick b := congrArg Subtype.val hab
    have hb := hpick b
    rw [← eqp] at hb
    have hc := ((hpick a).trans hb.symm).of_dvd (good a)
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime cop hc).eq_of_lt_of_lt a.isLt b.isLt)
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f inj

#print axioms prime_le_number_of_periods

end SierpinskiCoverBound
