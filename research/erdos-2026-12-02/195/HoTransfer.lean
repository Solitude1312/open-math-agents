import FourAP.Construction

namespace Erdos195.HoTransfer
open FourAP

private abbrev pos := explicitPermutation.symm

private theorem even_pairwise (n : ℕ) :
    (parityWord 0 (algorithmStage n)).Pairwise (fun a b => pos (2*a) < pos (2*b)) := by
  have ordered : (algorithmStage n).Pairwise (fun a b => pos a < pos b) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [← explicitPermutation_eq_getElem n i hi,
      ← explicitPermutation_eq_getElem n j hj, Equiv.symm_apply_apply] using! hij
  apply ordered.filterMap
  intro a a' haa b hb b' hb'
  split at hb <;> simp_all only [Option.some.injEq, reduceCtorEq]
  split at hb' <;> simp_all only [Option.some.injEq, reduceCtorEq]
  have h₁ : 2*b = a := by omega
  have h₂ : 2*b' = a' := by omega
  simpa only [h₁,h₂] using haa

theorem even_embed (proj : ∀ n, parityWord 0 (algorithmStage (2*n)) = algorithmStage n) :
    StrictMono (fun i => pos (2*explicitPermutation i)) := by
  intro i j hij
  let n := explicitPermutation j + 1
  have hm : explicitPermutation j ∈ algorithmStage n := algorithmStage_covers _ _ (by dsimp [n]; omega)
  obtain ⟨t,ht,heq⟩ := List.mem_iff_getElem.mp hm
  have h : t = j := explicitPermutation.injective ((explicitPermutation_eq_getElem n t ht).trans heq)
  subst t
  have hp := even_pairwise (2*n)
  rw [proj] at hp
  have hi := hij.trans ht
  have hp' := List.pairwise_iff_getElem.mp hp i j hi ht hij
  simpa only [← explicitPermutation_eq_getElem n i hi, ← explicitPermutation_eq_getElem n j ht] using hp'

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem stage5 : algorithmStage 5 = [0,1,3,2,11,7,15,9,5,6,4] := by decide +kernel

private theorem prefix5 : (List.range 11).map explicitPermutation = [0,1,3,2,11,7,15,9,5,6,4] := by
  rw [explicitPermutation_prefix 5 11 (by rw [stage5]; decide), stage5]
  rfl

theorem templates :
    (pos 0 < pos 3 ∧ pos 3 < pos 2 ∧ pos 2 < pos 5) ∧
    (pos 0 < pos 3 ∧ pos 3 < pos 2 ∧ pos 2 < pos 13) ∧
    (pos 0 < pos 6 ∧ pos 6 < pos 4 ∧ pos 4 < pos 10) := by
  have h : [explicitPermutation 0,explicitPermutation 1,explicitPermutation 2,
      explicitPermutation 3,explicitPermutation 4,explicitPermutation 5,explicitPermutation 6,
      explicitPermutation 7,explicitPermutation 8,explicitPermutation 9,explicitPermutation 10]
      = [0,1,3,2,11,7,15,9,5,6,4] := prefix5
  simp only [List.cons.injEq, and_true] at h
  have missing (m : ℕ) (hm : m = 10 ∨ m = 13) : 10 < pos m := by
    by_contra! hh
    have hx := explicitPermutation.apply_symm_apply m
    change explicitPermutation (pos m) = m at hx
    have mem : m ∈ (List.range 11).map explicitPermutation := List.mem_map.mpr ⟨pos m, List.mem_range.mpr (by omega), hx⟩
    rw [prefix5] at mem
    rcases hm with rfl | rfl <;> simp at mem
  obtain ⟨h0,-,h3,h2,-,-,-,-,h5,h6,h4⟩ := h
  have pos_eq {i x : ℕ} (e : explicitPermutation i = x) : pos x = i := by simp [←e]
  simp only [pos_eq h0, pos_eq h2, pos_eq h3, pos_eq h4, pos_eq h5, pos_eq h6]
  have := missing 10 (Or.inl rfl)
  have := missing 13 (Or.inr rfl)
  omega
end Erdos195.HoTransfer
