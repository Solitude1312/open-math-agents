import FourAP.Construction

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

#print axioms FourAP.even_projection_algorithmStage
