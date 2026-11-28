import OMAStatements.S_oeis_a352425
import Mathlib.Tactic.Ring

/-!
# Odd-length consecutive partitions and odd divisors

The mean of a run of length d=2t+1 is its integer middle part. The sum
is d times that middle part, and the least part is positive exactly
when the length fits below the inverse-triangular cutoff.

Source: https://oeis.org/A352425. Credit: @Solitude1312
-/

open OMA.S_oeis_a352425

namespace OMA.A352425

lemma centered_sum (l t : ℕ) : runSum l (2*t+1) = (2*t+1)*(l+t) := by
  rw [runSum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_id, Nat.add_sub_cancel,
    show (2*t+1)*(2*t) = 2*((2*t+1)*t) by ring, Nat.mul_div_cancel_left _ (by decide)]
  change (2*t+1)*l + (2*t+1)*t = (2*t+1)*(l+t)
  ring

private lemma root_iff (n d : ℕ) (hd : d ≤ n) :
    d ≤ triangularRoot n ↔ d*(d+1) ≤ 2*n := by
  constructor
  · intro h
    have hr : triangularRoot n*(triangularRoot n+1) ≤ 2*n :=
      Nat.findGreatest_spec (P := fun k => k*(k+1) ≤ 2*n) (Nat.zero_le n) (by simp)
    exact (Nat.mul_le_mul h (Nat.succ_le_succ h)).trans hr
  · exact Nat.le_findGreatest (P := fun k => k*(k+1) ≤ 2*n) hd

lemma row_length (n : ℕ) (hn : 0 < n) : (∑ z ∈ runs n, z.2) = ∑ d ∈ lengths n, d := by
  apply Finset.sum_bij (fun z _ => z.2)
  · rintro ⟨l,d⟩ hz
    obtain ⟨hmem, hod, hs⟩ := Finset.mem_filter.mp hz
    obtain ⟨hl,hd⟩ := Finset.mem_product.mp hmem
    obtain ⟨hl1,_⟩ := Finset.mem_Icc.mp hl
    obtain ⟨_,hdn⟩ := Finset.mem_Icc.mp hd
    obtain ⟨t, ht⟩ := hod
    change d = 2*t+1 at ht
    subst d
    change runSum l (2*t+1) = n at hs
    rw [centered_sum] at hs
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨⟨l+t, hs.symm⟩, hn.ne'⟩, ⟨t,rfl⟩, (root_iff n _ hdn).mpr ?_⟩
    rw [← hs, show 2*((2*t+1)*(l+t)) = (2*t+1)*(2*(l+t)) by ring]
    apply Nat.mul_le_mul_left
    change 1 ≤ l at hl1
    omega
  · rintro ⟨l,d⟩ h1 ⟨s,d'⟩ h2 he
    change d = d' at he
    subst d'
    obtain ⟨_, ho, hsum⟩ := Finset.mem_filter.mp h1
    have hsum' := (Finset.mem_filter.mp h2).2.2
    obtain ⟨t,ht⟩ := ho
    change d = 2*t+1 at ht
    subst d
    change runSum l (2*t+1) = n at hsum
    change runSum s (2*t+1) = n at hsum'
    rw [centered_sum] at hsum hsum'
    have hh := Nat.mul_left_cancel (by omega : 0<2*t+1) (hsum.trans hsum'.symm)
    have : l=s := by omega
    subst s
    rfl
  · intro d hd
    obtain ⟨hdiv, ⟨t,ht⟩, hroot⟩ := Finset.mem_filter.mp hd
    subst d
    have hdn := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hdiv)
    have htri := (root_iff n _ hdn).mp hroot
    obtain ⟨c,hc⟩ := Nat.dvd_of_mem_divisors hdiv
    have hcenter : t+1 ≤ c := by
      apply Nat.le_of_mul_le_mul_left (c := 2*(2*t+1)) _ (by omega)
      calc
        _ = (2*t+1)*(2*t+1+1) := by ring
        _ ≤ 2*n := htri
        _ = _ := by rw [hc]; ring
    have hcn : c ≤ n := Nat.le_of_dvd hn ⟨2*t+1, by rw [hc, Nat.mul_comm]⟩
    refine ⟨(c-t,2*t+1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, hdn⟩⟩,
      ⟨t,rfl⟩, ?_⟩, rfl⟩
    change runSum (c-t) (2*t+1) = n
    rw [centered_sum, Nat.sub_add_cancel (by omega : t ≤ c)]
    exact hc.symm
  · intro _ _
    rfl

end OMA.A352425

theorem OMA.solution : type_of% @OMA.S_oeis_a352425.main := by
  exact OMA.A352425.row_length
