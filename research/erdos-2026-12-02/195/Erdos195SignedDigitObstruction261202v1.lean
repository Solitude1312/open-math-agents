import Mathlib
import FourAP.Construction

/-!
# Fixed signed binary recodings in the attempt on Erdős 195

Uses Boon Suan Ho’s FourAP library at bfb90cbe1193b4c445cd101865512abc5f8dc8ee.
The last theorem rules out all surjective recodings of this form.
-/

namespace FourAP

theorem extendAlgorithm_empty_target (P : List ℕ) (hP : Safe bits P) :
    extendAlgorithm P ∅ = P := by
  rw [extendAlgorithm]
  split_ifs with hm
  · rw [reverseWordExecutable_eq]
    have hz (x : ℕ) (hx : x ∈ P) : x = 0 := by
      have le : x ≤ P.toFinset.sup id := Finset.le_sup (f := id) (by simpa using hx)
      omega
    symm
    apply (reverseWord_union_prefix hP.1 hz ∅).eq_of_length
    simp [reverseWord, List.toFinset_card_of_nodup hP.1]
  · have he := extendAlgorithm_empty_target (parityWord 0 P) (safe_parity (by decide) hP)
    have ho := extendAlgorithm_empty_target (parityWord 1 P) (safe_parity (by decide) hP)
    simp [parityTarget, he, ho]
termination_by P.toFinset.sup id
decreasing_by all_goals exact parityWord_max_lt (by decide) (by omega)

theorem even_projection_extend_pos (P : List ℕ) (hP : Safe bits P) (T : Finset ℕ)
    (hpos : P.toFinset.sup id ≠ 0) :
    parityWord 0 (extendAlgorithm P T) = extendAlgorithm (parityWord 0 P) (parityTarget 0 T) := by
  conv_lhs => rw [extendAlgorithm, dif_neg hpos]
  simp only [parityWord_append, parityWord_map_other (by decide : 1 < 2) (by decide : 0 ≠ 1),
    parityWord_map_same (by decide : 0 < 2), List.append_nil]
  exact prefix_append_drop (extendAlgorithm_spec _ _ (safe_parity (by decide) hP)).2.1

theorem even_projection_algorithmStage (n : ℕ) :
    parityWord 0 (algorithmStage n) = algorithmStage ((n+1)/2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < 2
    · have hcases : n = 0 ∨ n = 1 := by omega
      rcases hcases with rfl | rfl <;> decide +kernel
    have hp : (algorithmStage n).toFinset.sup id ≠ 0 := by
      have hmem := algorithmStage_covers n 1 (by omega)
      have hle : 1 ≤ (algorithmStage n).toFinset.sup id :=
        Finset.le_sup (f := id) (by simpa using hmem)
      omega
    rw [algorithmStage, even_projection_extend_pos _ (algorithmStage_safe n) _ hp, ih]
    by_cases he : n % 2 = 0
    · have hs : (n+1)/2 = n/2 := by omega
      have hn : (n+1+1)/2 = n/2+1 := by omega
      rw [hs, hn, algorithmStage]
      simp [parityTarget, Finset.filter_singleton, he]
    · have hn : (n+1+1)/2 = (n+1)/2 := by omega
      rw [hn]
      simp [parityTarget, Finset.filter_singleton, he, extendAlgorithm_empty_target _ (algorithmStage_safe _)]

end FourAP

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

namespace Erdos195.SignedBits

def readSigned (s : ℕ → ℤ) (j x : ℕ) : ℤ :=
  if h : x = 0 then 0 else
    (if x % 2 = 1 then s j else 0) + 2 * readSigned s (j + 1) (x / 2)
termination_by x

theorem readSigned_double (s : ℕ → ℤ) (j x : ℕ) :
    readSigned s j (2 * x) = 2 * readSigned s (j + 1) x := by
  by_cases h : x = 0
  · subst x
    rw [Nat.mul_zero, readSigned, readSigned]
    simp
  · rw [readSigned]
    simp [h]

private theorem readSigned_scale (s : ℕ → ℤ) (r j x : ℕ) :
    readSigned s j (2 ^ r * x) = (2 : ℤ) ^ r * readSigned s (j + r) x := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Nat.mul_assoc, readSigned_double, ih, pow_succ', mul_assoc]
    congr 3
    omega

/-- The four values occur in this order. -/
def Row (f : ℕ → ℕ) (a b c d : ℕ) : Prop :=
  ∃ i j k l : ℕ, i < j ∧ j < k ∧ k < l ∧ f i = a ∧ f j = b ∧ f k = c ∧ f l = d

def FourIn (f : ℕ → ℤ) : Prop :=
  ∃ i j k l : ℕ, i < j ∧ j < k ∧ k < l ∧ f i ≠ f j ∧
    f i + f k = 2 * f j ∧ f j + f l = 2 * f k

private theorem row_scale {f e : ℕ → ℕ} (he : StrictMono e) (hf : ∀ n, f (e n) = 2 * f n)
    {a b c d : ℕ} (h : Row f a b c d) (r : ℕ) :
    Row f (2 ^ r * a) (2 ^ r * b) (2 ^ r * c) (2 ^ r * d) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    obtain ⟨i,j,k,l,hij,hjk,hkl,hi,hj,hk,hl⟩ := ih
    exact ⟨e i,e j,e k,e l,he hij,he hjk,he hkl,
      by rw [hf,hi,pow_succ',Nat.mul_assoc], by rw [hf,hj,pow_succ',Nat.mul_assoc],
      by rw [hf,hk,pow_succ',Nat.mul_assoc], by rw [hf,hl,pow_succ',Nat.mul_assoc]⟩

private theorem four_of_row {f e : ℕ → ℕ} {s : ℕ → ℤ} (he : StrictMono e)
    (hf : ∀ n, f (e n) = 2 * f n) (r : ℕ) {a b c d : ℕ} (h : Row f a b c d)
    (hs : let v := readSigned s r
          v a ≠ v b ∧ v a + v c = 2 * v b ∧ v b + v d = 2 * v c) :
    FourIn (fun n => readSigned s 0 (f n)) := by
  obtain ⟨i,j,k,l,hij,hjk,hkl,hi,hj,hk,hl⟩ := row_scale he hf h r
  refine ⟨i,j,k,l,hij,hjk,hkl,?_⟩
  simp only [hi,hj,hk,hl,readSigned_scale,zero_add]
  obtain ⟨hne,h1,h2⟩ := hs
  refine ⟨fun x => hne (mul_left_cancel₀ (by positivity : (2 : ℤ)^r ≠ 0) x), ?_, ?_⟩
  · linear_combination (2 : ℤ)^r * h1
  · linear_combination (2 : ℤ)^r * h2

private theorem eval0 (s : ℕ → ℤ) (j : ℕ) : readSigned s j 0 = 0 := by
  rw [readSigned]
  norm_num

private theorem eval1 (s : ℕ → ℤ) (j : ℕ) : readSigned s j 1 = s j := by
  rw [readSigned]
  norm_num [eval0, Nat.add_assoc]

private theorem eval2 (s : ℕ → ℤ) (j : ℕ) : readSigned s j 2 = 2 * s (j + 1) := by
  rw [readSigned]
  norm_num [eval1, Nat.add_assoc]

private theorem eval3 (s : ℕ → ℤ) (j : ℕ) : readSigned s j 3 = s j + 2 * s (j + 1) := by
  rw [readSigned]
  norm_num [eval1, Nat.add_assoc]

private theorem eval4 (s : ℕ → ℤ) (j : ℕ) : readSigned s j 4 = 4 * s (j + 2) := by
  rw [readSigned]
  norm_num [eval2, Nat.add_assoc]
  ring

private theorem eval5 (s : ℕ → ℤ) (j : ℕ) : readSigned s j 5 = s j + 4 * s (j + 2) := by
  rw [readSigned]
  norm_num [eval2, Nat.add_assoc]
  ring

private theorem eval6 (s : ℕ → ℤ) (j : ℕ) : readSigned s j 6 = 2 * s (j + 1) + 4 * s (j + 2) := by
  rw [readSigned]
  norm_num [eval3, Nat.add_assoc]
  ring

private theorem eval10 (s : ℕ → ℤ) (j : ℕ) : readSigned s j 10 = 2 * s (j + 1) + 8 * s (j + 3) := by
  rw [readSigned]
  norm_num [eval5, Nat.add_assoc]
  ring

private theorem eval13 (s : ℕ → ℤ) (j : ℕ) : readSigned s j 13 = s j + 4 * s (j + 2) + 8 * s (j + 3) := by
  rw [readSigned]
  norm_num [eval6, Nat.add_assoc]
  ring

/-- A single change of sign at any bit forces a four-term progression in any
    self-similar enumeration containing the three specified rows. -/
theorem sign_change_forces_four {f e : ℕ → ℕ} (he : StrictMono e)
    (hf : ∀ n, f (e n) = 2 * f n) (ha : Row f 0 3 2 5)
    (hb : Row f 0 3 2 13) (hc : Row f 0 6 4 10)
    (s : ℕ → ℤ) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (r : ℕ) (hr : s r ≠ s (r+1)) : FourIn (fun n => readSigned s 0 (f n)) := by
  have hab : s (r+1) = -s r := by rcases hs r with h|h <;> rcases hs (r+1) with h'|h' <;> omega
  have hn : s r ≠ 0 := by rcases hs r with h|h <;> omega
  have eq_or_neg (j : ℕ) : s j = s r ∨ s j = -s r := by
    rcases hs j with h|h <;> rcases hs r with h'|h' <;> omega
  rcases eq_or_neg (r+2) with h2|h2
  · rcases eq_or_neg (r+3) with h3|h3
    · apply four_of_row he hf r hc
      dsimp only
      simp only [eval0, eval6, eval4, eval10]
      omega
    · apply four_of_row he hf r hb
      dsimp only
      simp only [eval0, eval3, eval2, eval13]
      omega
  · apply four_of_row he hf r ha
    dsimp only
    simp only [eval0, eval3, eval2, eval5]
    omega



end Erdos195.SignedBits

namespace Erdos195
open FourAP SignedBits

private theorem hoRow {a b c d : ℕ}
    (h : explicitPermutation.symm a < explicitPermutation.symm b ∧
         explicitPermutation.symm b < explicitPermutation.symm c ∧
         explicitPermutation.symm c < explicitPermutation.symm d) :
    Row explicitPermutation a b c d :=
  ⟨_, _, _, _, h.1, h.2.1, h.2.2, explicitPermutation.apply_symm_apply a,
    explicitPermutation.apply_symm_apply b, explicitPermutation.apply_symm_apply c,
    explicitPermutation.apply_symm_apply d⟩

/-- A change between any two adjacent digit signs forces an ordered nonconstant 4AP. -/
theorem ho_signed_obstruction (s : ℕ → ℤ) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (r : ℕ) (hr : s r ≠ s (r+1)) :
    FourIn (fun n => readSigned s 0 (explicitPermutation n)) := by
  have proj (n : ℕ) : parityWord 0 (algorithmStage (2*n)) = algorithmStage n := by
    rw [even_projection_algorithmStage, show (2*n+1)/2 = n by omega]
  have h := HoTransfer.templates
  exact sign_change_forces_four (HoTransfer.even_embed proj)
    (fun n => explicitPermutation.apply_symm_apply _) (hoRow h.1) (hoRow h.2.1) (hoRow h.2.2) s hs r hr

private theorem read_constant {s : ℕ → ℤ} {c : ℤ} (hc : ∀ j, s j = c) (x j : ℕ) :
    readSigned s j x = c * x := by
  induction x using Nat.strong_induction_on generalizing j with
  | h x ih =>
    by_cases hx : x = 0
    · subst x
      simp [readSigned]
    · rw [readSigned]
      rw [dif_neg hx, ih (x / 2) (by omega), hc]
      by_cases ho : x % 2 = 1
      · rw [if_pos ho]
        have hv : (x : ℤ) = 1 + 2 * (x/2 : ℕ) := by omega
        rw [hv]
        ring
      · rw [if_neg ho]
        have hv : (x : ℤ) = 2 * (x/2 : ℕ) := by omega
        rw [hv]
        ring
/-- This family cannot give a 4AP-free enumeration of all signed integers. -/
theorem ho_signed_surjective_has_four (s : ℕ → ℤ) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (onto : Function.Surjective (fun n => readSigned s 0 (explicitPermutation n))) :
    FourIn (fun n => readSigned s 0 (explicitPermutation n)) := by
  by_cases h : ∃ j, s j ≠ s (j+1)
  · obtain ⟨j,hj⟩ := h
    exact ho_signed_obstruction s hs j hj
  · push Not at h
    have hc (j) : s j = s 0 := by
      induction j with
      | zero => rfl
      | succ j ih => exact (h j).symm.trans ih
    obtain ⟨n, hn⟩ := onto (-s 0)
    dsimp only at hn
    rw [read_constant hc] at hn
    rcases hs 0 with h0|h0
    · simp [h0] at hn
    · simp [h0] at hn
      omega

#print axioms ho_signed_surjective_has_four
end Erdos195
