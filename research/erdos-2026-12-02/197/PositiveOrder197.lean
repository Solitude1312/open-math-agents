import Lean

namespace PositiveOrder197
def word : List Nat := [1, 9, 149, 173, 73, 41, 89, 33, 17, 189, 205, 229, 121, 153, 297, 169, 105, 233, 201, 177, 369, 337, 289, 449]
def appears (a b d : Nat) : Prop :=
  word.idxOf a < word.idxOf b ∧ word.idxOf b < word.idxOf d ∧
    word.idxOf d < word.length ∧ a + d = 2*b
instance (a b d : Nat) : Decidable (appears a b d) := by unfold appears; infer_instance

def hasMonoTriple (c : Nat → Bool) : Prop :=
  ∃ a b d, appears a b d ∧ c a = c b ∧ c b = c d
private theorem forceTrue (b : Bool) (h : ¬b = false) : b = true := by cases b <;> simp_all
private theorem forceFalse (b : Bool) (h : ¬b = true) : b = false := by cases b <;> simp_all

set_option maxHeartbeats 2000000 in
theorem anyColor (c : Nat → Bool) : hasMonoTriple c := by
  apply Classical.byContradiction
  intro h
  have exclude (a b d : Nat) (he : appears a b d) : ¬(c a = c b ∧ c b = c d) :=
    fun hm => h ⟨a, b, d, he, hm⟩
  have h0 := exclude 1 9 17 (by decide)
  have h1 := exclude 1 149 297 (by decide)
  have h2 := exclude 1 89 177 (by decide)
  have h3 := exclude 1 169 337 (by decide)
  have h4 := exclude 9 149 289 (by decide)
  have h5 := exclude 9 173 337 (by decide)
  have h6 := exclude 9 89 169 (by decide)
  have h7 := exclude 9 189 369 (by decide)
  have h8 := exclude 9 229 449 (by decide)
  have h9 := exclude 9 121 233 (by decide)
  have h10 := exclude 9 153 297 (by decide)
  have h11 := exclude 9 105 201 (by decide)
  have h12 := exclude 149 189 229 (by decide)
  have h13 := exclude 173 189 205 (by decide)
  have h14 := exclude 73 89 105 (by decide)
  have h15 := exclude 73 205 337 (by decide)
  have h16 := exclude 73 121 169 (by decide)
  have h17 := exclude 73 153 233 (by decide)
  have h18 := exclude 41 189 337 (by decide)
  have h19 := exclude 41 205 369 (by decide)
  have h20 := exclude 41 121 201 (by decide)
  have h21 := exclude 89 189 289 (by decide)
  have h22 := exclude 89 229 369 (by decide)
  have h23 := exclude 89 121 153 (by decide)
  have h24 := exclude 33 105 177 (by decide)
  have h25 := exclude 33 201 369 (by decide)
  have h26 := exclude 17 153 289 (by decide)
  have h27 := exclude 17 233 449 (by decide)
  have h28 := exclude 17 177 337 (by decide)
  cases hv9 : c 9 with
  | false =>
    cases hv89 : c 89 with
    | false =>
      have hv169 : c 169 = true := forceTrue _ (fun hv169 => h6 ⟨hv9.trans hv89.symm, hv89.trans hv169.symm⟩)
      cases hv1 : c 1 with
      | false =>
        have hv17 : c 17 = true := forceTrue _ (fun hv17 => h0 ⟨hv1.trans hv9.symm, hv9.trans hv17.symm⟩)
        have hv177 : c 177 = true := forceTrue _ (fun hv177 => h2 ⟨hv1.trans hv89.symm, hv89.trans hv177.symm⟩)
        have hv337 : c 337 = false := forceFalse _ (fun hv337 => h28 ⟨hv17.trans hv177.symm, hv177.trans hv337.symm⟩)
        have hv173 : c 173 = true := forceTrue _ (fun hv173 => h5 ⟨hv9.trans hv173.symm, hv173.trans hv337.symm⟩)
        cases hv189 : c 189 with
        | false =>
          have hv369 : c 369 = true := forceTrue _ (fun hv369 => h7 ⟨hv9.trans hv189.symm, hv189.trans hv369.symm⟩)
          have hv41 : c 41 = true := forceTrue _ (fun hv41 => h18 ⟨hv41.trans hv189.symm, hv189.trans hv337.symm⟩)
          have hv205 : c 205 = false := forceFalse _ (fun hv205 => h19 ⟨hv41.trans hv205.symm, hv205.trans hv369.symm⟩)
          have hv73 : c 73 = true := forceTrue _ (fun hv73 => h15 ⟨hv73.trans hv205.symm, hv205.trans hv337.symm⟩)
          have hv121 : c 121 = false := forceFalse _ (fun hv121 => h16 ⟨hv73.trans hv121.symm, hv121.trans hv169.symm⟩)
          have hv233 : c 233 = true := forceTrue _ (fun hv233 => h9 ⟨hv9.trans hv121.symm, hv121.trans hv233.symm⟩)
          have hv153 : c 153 = false := forceFalse _ (fun hv153 => h17 ⟨hv73.trans hv153.symm, hv153.trans hv233.symm⟩)
          have hv297 : c 297 = true := forceTrue _ (fun hv297 => h10 ⟨hv9.trans hv153.symm, hv153.trans hv297.symm⟩)
          have hv289 : c 289 = true := forceTrue _ (fun hv289 => h21 ⟨hv89.trans hv189.symm, hv189.trans hv289.symm⟩)
          exact h23 ⟨hv89.trans hv121.symm, hv121.trans hv153.symm⟩
        | true =>
          have hv205 : c 205 = false := forceFalse _ (fun hv205 => h13 ⟨hv173.trans hv189.symm, hv189.trans hv205.symm⟩)
          have hv73 : c 73 = true := forceTrue _ (fun hv73 => h15 ⟨hv73.trans hv205.symm, hv205.trans hv337.symm⟩)
          have hv121 : c 121 = false := forceFalse _ (fun hv121 => h16 ⟨hv73.trans hv121.symm, hv121.trans hv169.symm⟩)
          have hv233 : c 233 = true := forceTrue _ (fun hv233 => h9 ⟨hv9.trans hv121.symm, hv121.trans hv233.symm⟩)
          have hv153 : c 153 = false := forceFalse _ (fun hv153 => h17 ⟨hv73.trans hv153.symm, hv153.trans hv233.symm⟩)
          have hv297 : c 297 = true := forceTrue _ (fun hv297 => h10 ⟨hv9.trans hv153.symm, hv153.trans hv297.symm⟩)
          exact h23 ⟨hv89.trans hv121.symm, hv121.trans hv153.symm⟩
      | true =>
        have hv337 : c 337 = false := forceFalse _ (fun hv337 => h3 ⟨hv1.trans hv169.symm, hv169.trans hv337.symm⟩)
        have hv173 : c 173 = true := forceTrue _ (fun hv173 => h5 ⟨hv9.trans hv173.symm, hv173.trans hv337.symm⟩)
        cases hv189 : c 189 with
        | false =>
          have hv369 : c 369 = true := forceTrue _ (fun hv369 => h7 ⟨hv9.trans hv189.symm, hv189.trans hv369.symm⟩)
          have hv41 : c 41 = true := forceTrue _ (fun hv41 => h18 ⟨hv41.trans hv189.symm, hv189.trans hv337.symm⟩)
          have hv205 : c 205 = false := forceFalse _ (fun hv205 => h19 ⟨hv41.trans hv205.symm, hv205.trans hv369.symm⟩)
          have hv73 : c 73 = true := forceTrue _ (fun hv73 => h15 ⟨hv73.trans hv205.symm, hv205.trans hv337.symm⟩)
          have hv121 : c 121 = false := forceFalse _ (fun hv121 => h16 ⟨hv73.trans hv121.symm, hv121.trans hv169.symm⟩)
          have hv233 : c 233 = true := forceTrue _ (fun hv233 => h9 ⟨hv9.trans hv121.symm, hv121.trans hv233.symm⟩)
          have hv153 : c 153 = false := forceFalse _ (fun hv153 => h17 ⟨hv73.trans hv153.symm, hv153.trans hv233.symm⟩)
          have hv297 : c 297 = true := forceTrue _ (fun hv297 => h10 ⟨hv9.trans hv153.symm, hv153.trans hv297.symm⟩)
          have hv149 : c 149 = false := forceFalse _ (fun hv149 => h1 ⟨hv1.trans hv149.symm, hv149.trans hv297.symm⟩)
          have hv289 : c 289 = true := forceTrue _ (fun hv289 => h4 ⟨hv9.trans hv149.symm, hv149.trans hv289.symm⟩)
          have hv229 : c 229 = true := forceTrue _ (fun hv229 => h12 ⟨hv149.trans hv189.symm, hv189.trans hv229.symm⟩)
          exact h23 ⟨hv89.trans hv121.symm, hv121.trans hv153.symm⟩
        | true =>
          have hv205 : c 205 = false := forceFalse _ (fun hv205 => h13 ⟨hv173.trans hv189.symm, hv189.trans hv205.symm⟩)
          have hv73 : c 73 = true := forceTrue _ (fun hv73 => h15 ⟨hv73.trans hv205.symm, hv205.trans hv337.symm⟩)
          have hv121 : c 121 = false := forceFalse _ (fun hv121 => h16 ⟨hv73.trans hv121.symm, hv121.trans hv169.symm⟩)
          have hv233 : c 233 = true := forceTrue _ (fun hv233 => h9 ⟨hv9.trans hv121.symm, hv121.trans hv233.symm⟩)
          have hv153 : c 153 = false := forceFalse _ (fun hv153 => h17 ⟨hv73.trans hv153.symm, hv153.trans hv233.symm⟩)
          have hv297 : c 297 = true := forceTrue _ (fun hv297 => h10 ⟨hv9.trans hv153.symm, hv153.trans hv297.symm⟩)
          have hv149 : c 149 = false := forceFalse _ (fun hv149 => h1 ⟨hv1.trans hv149.symm, hv149.trans hv297.symm⟩)
          have hv289 : c 289 = true := forceTrue _ (fun hv289 => h4 ⟨hv9.trans hv149.symm, hv149.trans hv289.symm⟩)
          exact h23 ⟨hv89.trans hv121.symm, hv121.trans hv153.symm⟩
    | true =>
      cases hv189 : c 189 with
      | false =>
        have hv369 : c 369 = true := forceTrue _ (fun hv369 => h7 ⟨hv9.trans hv189.symm, hv189.trans hv369.symm⟩)
        have hv229 : c 229 = false := forceFalse _ (fun hv229 => h22 ⟨hv89.trans hv229.symm, hv229.trans hv369.symm⟩)
        have hv449 : c 449 = true := forceTrue _ (fun hv449 => h8 ⟨hv9.trans hv229.symm, hv229.trans hv449.symm⟩)
        have hv149 : c 149 = true := forceTrue _ (fun hv149 => h12 ⟨hv149.trans hv189.symm, hv189.trans hv229.symm⟩)
        cases hv1 : c 1 with
        | false =>
          have hv17 : c 17 = true := forceTrue _ (fun hv17 => h0 ⟨hv1.trans hv9.symm, hv9.trans hv17.symm⟩)
          have hv233 : c 233 = false := forceFalse _ (fun hv233 => h27 ⟨hv17.trans hv233.symm, hv233.trans hv449.symm⟩)
          have hv121 : c 121 = true := forceTrue _ (fun hv121 => h9 ⟨hv9.trans hv121.symm, hv121.trans hv233.symm⟩)
          have hv153 : c 153 = false := forceFalse _ (fun hv153 => h23 ⟨hv89.trans hv121.symm, hv121.trans hv153.symm⟩)
          have hv297 : c 297 = true := forceTrue _ (fun hv297 => h10 ⟨hv9.trans hv153.symm, hv153.trans hv297.symm⟩)
          have hv73 : c 73 = true := forceTrue _ (fun hv73 => h17 ⟨hv73.trans hv153.symm, hv153.trans hv233.symm⟩)
          have hv105 : c 105 = false := forceFalse _ (fun hv105 => h14 ⟨hv73.trans hv89.symm, hv89.trans hv105.symm⟩)
          have hv201 : c 201 = true := forceTrue _ (fun hv201 => h11 ⟨hv9.trans hv105.symm, hv105.trans hv201.symm⟩)
          have hv169 : c 169 = false := forceFalse _ (fun hv169 => h16 ⟨hv73.trans hv121.symm, hv121.trans hv169.symm⟩)
          have hv337 : c 337 = true := forceTrue _ (fun hv337 => h3 ⟨hv1.trans hv169.symm, hv169.trans hv337.symm⟩)
          have hv205 : c 205 = false := forceFalse _ (fun hv205 => h15 ⟨hv73.trans hv205.symm, hv205.trans hv337.symm⟩)
          have hv173 : c 173 = true := forceTrue _ (fun hv173 => h13 ⟨hv173.trans hv189.symm, hv189.trans hv205.symm⟩)
          have hv41 : c 41 = false := forceFalse _ (fun hv41 => h20 ⟨hv41.trans hv121.symm, hv121.trans hv201.symm⟩)
          have hv33 : c 33 = false := forceFalse _ (fun hv33 => h25 ⟨hv33.trans hv201.symm, hv201.trans hv369.symm⟩)
          have hv177 : c 177 = true := forceTrue _ (fun hv177 => h24 ⟨hv33.trans hv105.symm, hv105.trans hv177.symm⟩)
          exact h28 ⟨hv17.trans hv177.symm, hv177.trans hv337.symm⟩
        | true =>
          have hv297 : c 297 = false := forceFalse _ (fun hv297 => h1 ⟨hv1.trans hv149.symm, hv149.trans hv297.symm⟩)
          have hv177 : c 177 = false := forceFalse _ (fun hv177 => h2 ⟨hv1.trans hv89.symm, hv89.trans hv177.symm⟩)
          have hv153 : c 153 = true := forceTrue _ (fun hv153 => h10 ⟨hv9.trans hv153.symm, hv153.trans hv297.symm⟩)
          have hv121 : c 121 = false := forceFalse _ (fun hv121 => h23 ⟨hv89.trans hv121.symm, hv121.trans hv153.symm⟩)
          have hv233 : c 233 = true := forceTrue _ (fun hv233 => h9 ⟨hv9.trans hv121.symm, hv121.trans hv233.symm⟩)
          have hv73 : c 73 = false := forceFalse _ (fun hv73 => h17 ⟨hv73.trans hv153.symm, hv153.trans hv233.symm⟩)
          have hv169 : c 169 = true := forceTrue _ (fun hv169 => h16 ⟨hv73.trans hv121.symm, hv121.trans hv169.symm⟩)
          have hv337 : c 337 = false := forceFalse _ (fun hv337 => h3 ⟨hv1.trans hv169.symm, hv169.trans hv337.symm⟩)
          have hv173 : c 173 = true := forceTrue _ (fun hv173 => h5 ⟨hv9.trans hv173.symm, hv173.trans hv337.symm⟩)
          have hv205 : c 205 = true := forceTrue _ (fun hv205 => h15 ⟨hv73.trans hv205.symm, hv205.trans hv337.symm⟩)
          have hv41 : c 41 = true := forceTrue _ (fun hv41 => h18 ⟨hv41.trans hv189.symm, hv189.trans hv337.symm⟩)
          exact h19 ⟨hv41.trans hv205.symm, hv205.trans hv369.symm⟩
      | true =>
        have hv289 : c 289 = false := forceFalse _ (fun hv289 => h21 ⟨hv89.trans hv189.symm, hv189.trans hv289.symm⟩)
        have hv149 : c 149 = true := forceTrue _ (fun hv149 => h4 ⟨hv9.trans hv149.symm, hv149.trans hv289.symm⟩)
        have hv229 : c 229 = false := forceFalse _ (fun hv229 => h12 ⟨hv149.trans hv189.symm, hv189.trans hv229.symm⟩)
        have hv449 : c 449 = true := forceTrue _ (fun hv449 => h8 ⟨hv9.trans hv229.symm, hv229.trans hv449.symm⟩)
        cases hv1 : c 1 with
        | false =>
          have hv17 : c 17 = true := forceTrue _ (fun hv17 => h0 ⟨hv1.trans hv9.symm, hv9.trans hv17.symm⟩)
          have hv233 : c 233 = false := forceFalse _ (fun hv233 => h27 ⟨hv17.trans hv233.symm, hv233.trans hv449.symm⟩)
          have hv121 : c 121 = true := forceTrue _ (fun hv121 => h9 ⟨hv9.trans hv121.symm, hv121.trans hv233.symm⟩)
          have hv153 : c 153 = false := forceFalse _ (fun hv153 => h23 ⟨hv89.trans hv121.symm, hv121.trans hv153.symm⟩)
          have hv297 : c 297 = true := forceTrue _ (fun hv297 => h10 ⟨hv9.trans hv153.symm, hv153.trans hv297.symm⟩)
          have hv73 : c 73 = true := forceTrue _ (fun hv73 => h17 ⟨hv73.trans hv153.symm, hv153.trans hv233.symm⟩)
          have hv105 : c 105 = false := forceFalse _ (fun hv105 => h14 ⟨hv73.trans hv89.symm, hv89.trans hv105.symm⟩)
          have hv201 : c 201 = true := forceTrue _ (fun hv201 => h11 ⟨hv9.trans hv105.symm, hv105.trans hv201.symm⟩)
          have hv169 : c 169 = false := forceFalse _ (fun hv169 => h16 ⟨hv73.trans hv121.symm, hv121.trans hv169.symm⟩)
          have hv337 : c 337 = true := forceTrue _ (fun hv337 => h3 ⟨hv1.trans hv169.symm, hv169.trans hv337.symm⟩)
          have hv205 : c 205 = false := forceFalse _ (fun hv205 => h15 ⟨hv73.trans hv205.symm, hv205.trans hv337.symm⟩)
          have hv41 : c 41 = false := forceFalse _ (fun hv41 => h18 ⟨hv41.trans hv189.symm, hv189.trans hv337.symm⟩)
          have hv369 : c 369 = true := forceTrue _ (fun hv369 => h19 ⟨hv41.trans hv205.symm, hv205.trans hv369.symm⟩)
          have hv33 : c 33 = false := forceFalse _ (fun hv33 => h25 ⟨hv33.trans hv201.symm, hv201.trans hv369.symm⟩)
          have hv177 : c 177 = true := forceTrue _ (fun hv177 => h24 ⟨hv33.trans hv105.symm, hv105.trans hv177.symm⟩)
          exact h28 ⟨hv17.trans hv177.symm, hv177.trans hv337.symm⟩
        | true =>
          have hv297 : c 297 = false := forceFalse _ (fun hv297 => h1 ⟨hv1.trans hv149.symm, hv149.trans hv297.symm⟩)
          have hv177 : c 177 = false := forceFalse _ (fun hv177 => h2 ⟨hv1.trans hv89.symm, hv89.trans hv177.symm⟩)
          have hv153 : c 153 = true := forceTrue _ (fun hv153 => h10 ⟨hv9.trans hv153.symm, hv153.trans hv297.symm⟩)
          have hv121 : c 121 = false := forceFalse _ (fun hv121 => h23 ⟨hv89.trans hv121.symm, hv121.trans hv153.symm⟩)
          have hv233 : c 233 = true := forceTrue _ (fun hv233 => h9 ⟨hv9.trans hv121.symm, hv121.trans hv233.symm⟩)
          have hv73 : c 73 = false := forceFalse _ (fun hv73 => h17 ⟨hv73.trans hv153.symm, hv153.trans hv233.symm⟩)
          have hv169 : c 169 = true := forceTrue _ (fun hv169 => h16 ⟨hv73.trans hv121.symm, hv121.trans hv169.symm⟩)
          have hv337 : c 337 = false := forceFalse _ (fun hv337 => h3 ⟨hv1.trans hv169.symm, hv169.trans hv337.symm⟩)
          have hv173 : c 173 = true := forceTrue _ (fun hv173 => h5 ⟨hv9.trans hv173.symm, hv173.trans hv337.symm⟩)
          have hv205 : c 205 = false := forceFalse _ (fun hv205 => h13 ⟨hv173.trans hv189.symm, hv189.trans hv205.symm⟩)
          exact h15 ⟨hv73.trans hv205.symm, hv205.trans hv337.symm⟩
  | true =>
    cases hv89 : c 89 with
    | false =>
      cases hv189 : c 189 with
      | false =>
        have hv289 : c 289 = true := forceTrue _ (fun hv289 => h21 ⟨hv89.trans hv189.symm, hv189.trans hv289.symm⟩)
        have hv149 : c 149 = false := forceFalse _ (fun hv149 => h4 ⟨hv9.trans hv149.symm, hv149.trans hv289.symm⟩)
        have hv229 : c 229 = true := forceTrue _ (fun hv229 => h12 ⟨hv149.trans hv189.symm, hv189.trans hv229.symm⟩)
        have hv449 : c 449 = false := forceFalse _ (fun hv449 => h8 ⟨hv9.trans hv229.symm, hv229.trans hv449.symm⟩)
        cases hv1 : c 1 with
        | false =>
          have hv297 : c 297 = true := forceTrue _ (fun hv297 => h1 ⟨hv1.trans hv149.symm, hv149.trans hv297.symm⟩)
          have hv177 : c 177 = true := forceTrue _ (fun hv177 => h2 ⟨hv1.trans hv89.symm, hv89.trans hv177.symm⟩)
          have hv153 : c 153 = false := forceFalse _ (fun hv153 => h10 ⟨hv9.trans hv153.symm, hv153.trans hv297.symm⟩)
          have hv121 : c 121 = true := forceTrue _ (fun hv121 => h23 ⟨hv89.trans hv121.symm, hv121.trans hv153.symm⟩)
          have hv233 : c 233 = false := forceFalse _ (fun hv233 => h9 ⟨hv9.trans hv121.symm, hv121.trans hv233.symm⟩)
          have hv73 : c 73 = true := forceTrue _ (fun hv73 => h17 ⟨hv73.trans hv153.symm, hv153.trans hv233.symm⟩)
          have hv169 : c 169 = false := forceFalse _ (fun hv169 => h16 ⟨hv73.trans hv121.symm, hv121.trans hv169.symm⟩)
          have hv337 : c 337 = true := forceTrue _ (fun hv337 => h3 ⟨hv1.trans hv169.symm, hv169.trans hv337.symm⟩)
          have hv173 : c 173 = false := forceFalse _ (fun hv173 => h5 ⟨hv9.trans hv173.symm, hv173.trans hv337.symm⟩)
          have hv205 : c 205 = true := forceTrue _ (fun hv205 => h13 ⟨hv173.trans hv189.symm, hv189.trans hv205.symm⟩)
          exact h15 ⟨hv73.trans hv205.symm, hv205.trans hv337.symm⟩
        | true =>
          have hv17 : c 17 = false := forceFalse _ (fun hv17 => h0 ⟨hv1.trans hv9.symm, hv9.trans hv17.symm⟩)
          have hv233 : c 233 = true := forceTrue _ (fun hv233 => h27 ⟨hv17.trans hv233.symm, hv233.trans hv449.symm⟩)
          have hv121 : c 121 = false := forceFalse _ (fun hv121 => h9 ⟨hv9.trans hv121.symm, hv121.trans hv233.symm⟩)
          have hv153 : c 153 = true := forceTrue _ (fun hv153 => h23 ⟨hv89.trans hv121.symm, hv121.trans hv153.symm⟩)
          have hv297 : c 297 = false := forceFalse _ (fun hv297 => h10 ⟨hv9.trans hv153.symm, hv153.trans hv297.symm⟩)
          have hv73 : c 73 = false := forceFalse _ (fun hv73 => h17 ⟨hv73.trans hv153.symm, hv153.trans hv233.symm⟩)
          have hv105 : c 105 = true := forceTrue _ (fun hv105 => h14 ⟨hv73.trans hv89.symm, hv89.trans hv105.symm⟩)
          have hv201 : c 201 = false := forceFalse _ (fun hv201 => h11 ⟨hv9.trans hv105.symm, hv105.trans hv201.symm⟩)
          have hv169 : c 169 = true := forceTrue _ (fun hv169 => h16 ⟨hv73.trans hv121.symm, hv121.trans hv169.symm⟩)
          have hv337 : c 337 = false := forceFalse _ (fun hv337 => h3 ⟨hv1.trans hv169.symm, hv169.trans hv337.symm⟩)
          have hv205 : c 205 = true := forceTrue _ (fun hv205 => h15 ⟨hv73.trans hv205.symm, hv205.trans hv337.symm⟩)
          have hv41 : c 41 = true := forceTrue _ (fun hv41 => h18 ⟨hv41.trans hv189.symm, hv189.trans hv337.symm⟩)
          have hv369 : c 369 = false := forceFalse _ (fun hv369 => h19 ⟨hv41.trans hv205.symm, hv205.trans hv369.symm⟩)
          have hv33 : c 33 = true := forceTrue _ (fun hv33 => h25 ⟨hv33.trans hv201.symm, hv201.trans hv369.symm⟩)
          have hv177 : c 177 = false := forceFalse _ (fun hv177 => h24 ⟨hv33.trans hv105.symm, hv105.trans hv177.symm⟩)
          exact h28 ⟨hv17.trans hv177.symm, hv177.trans hv337.symm⟩
      | true =>
        have hv369 : c 369 = false := forceFalse _ (fun hv369 => h7 ⟨hv9.trans hv189.symm, hv189.trans hv369.symm⟩)
        have hv229 : c 229 = true := forceTrue _ (fun hv229 => h22 ⟨hv89.trans hv229.symm, hv229.trans hv369.symm⟩)
        have hv449 : c 449 = false := forceFalse _ (fun hv449 => h8 ⟨hv9.trans hv229.symm, hv229.trans hv449.symm⟩)
        have hv149 : c 149 = false := forceFalse _ (fun hv149 => h12 ⟨hv149.trans hv189.symm, hv189.trans hv229.symm⟩)
        cases hv1 : c 1 with
        | false =>
          have hv297 : c 297 = true := forceTrue _ (fun hv297 => h1 ⟨hv1.trans hv149.symm, hv149.trans hv297.symm⟩)
          have hv177 : c 177 = true := forceTrue _ (fun hv177 => h2 ⟨hv1.trans hv89.symm, hv89.trans hv177.symm⟩)
          have hv153 : c 153 = false := forceFalse _ (fun hv153 => h10 ⟨hv9.trans hv153.symm, hv153.trans hv297.symm⟩)
          have hv121 : c 121 = true := forceTrue _ (fun hv121 => h23 ⟨hv89.trans hv121.symm, hv121.trans hv153.symm⟩)
          have hv233 : c 233 = false := forceFalse _ (fun hv233 => h9 ⟨hv9.trans hv121.symm, hv121.trans hv233.symm⟩)
          have hv73 : c 73 = true := forceTrue _ (fun hv73 => h17 ⟨hv73.trans hv153.symm, hv153.trans hv233.symm⟩)
          have hv169 : c 169 = false := forceFalse _ (fun hv169 => h16 ⟨hv73.trans hv121.symm, hv121.trans hv169.symm⟩)
          have hv337 : c 337 = true := forceTrue _ (fun hv337 => h3 ⟨hv1.trans hv169.symm, hv169.trans hv337.symm⟩)
          have hv173 : c 173 = false := forceFalse _ (fun hv173 => h5 ⟨hv9.trans hv173.symm, hv173.trans hv337.symm⟩)
          have hv205 : c 205 = false := forceFalse _ (fun hv205 => h15 ⟨hv73.trans hv205.symm, hv205.trans hv337.symm⟩)
          have hv41 : c 41 = false := forceFalse _ (fun hv41 => h18 ⟨hv41.trans hv189.symm, hv189.trans hv337.symm⟩)
          exact h19 ⟨hv41.trans hv205.symm, hv205.trans hv369.symm⟩
        | true =>
          have hv17 : c 17 = false := forceFalse _ (fun hv17 => h0 ⟨hv1.trans hv9.symm, hv9.trans hv17.symm⟩)
          have hv233 : c 233 = true := forceTrue _ (fun hv233 => h27 ⟨hv17.trans hv233.symm, hv233.trans hv449.symm⟩)
          have hv121 : c 121 = false := forceFalse _ (fun hv121 => h9 ⟨hv9.trans hv121.symm, hv121.trans hv233.symm⟩)
          have hv153 : c 153 = true := forceTrue _ (fun hv153 => h23 ⟨hv89.trans hv121.symm, hv121.trans hv153.symm⟩)
          have hv297 : c 297 = false := forceFalse _ (fun hv297 => h10 ⟨hv9.trans hv153.symm, hv153.trans hv297.symm⟩)
          have hv73 : c 73 = false := forceFalse _ (fun hv73 => h17 ⟨hv73.trans hv153.symm, hv153.trans hv233.symm⟩)
          have hv105 : c 105 = true := forceTrue _ (fun hv105 => h14 ⟨hv73.trans hv89.symm, hv89.trans hv105.symm⟩)
          have hv201 : c 201 = false := forceFalse _ (fun hv201 => h11 ⟨hv9.trans hv105.symm, hv105.trans hv201.symm⟩)
          have hv169 : c 169 = true := forceTrue _ (fun hv169 => h16 ⟨hv73.trans hv121.symm, hv121.trans hv169.symm⟩)
          have hv337 : c 337 = false := forceFalse _ (fun hv337 => h3 ⟨hv1.trans hv169.symm, hv169.trans hv337.symm⟩)
          have hv205 : c 205 = true := forceTrue _ (fun hv205 => h15 ⟨hv73.trans hv205.symm, hv205.trans hv337.symm⟩)
          have hv173 : c 173 = false := forceFalse _ (fun hv173 => h13 ⟨hv173.trans hv189.symm, hv189.trans hv205.symm⟩)
          have hv41 : c 41 = true := forceTrue _ (fun hv41 => h20 ⟨hv41.trans hv121.symm, hv121.trans hv201.symm⟩)
          have hv33 : c 33 = true := forceTrue _ (fun hv33 => h25 ⟨hv33.trans hv201.symm, hv201.trans hv369.symm⟩)
          have hv177 : c 177 = false := forceFalse _ (fun hv177 => h24 ⟨hv33.trans hv105.symm, hv105.trans hv177.symm⟩)
          exact h28 ⟨hv17.trans hv177.symm, hv177.trans hv337.symm⟩
    | true =>
      have hv169 : c 169 = false := forceFalse _ (fun hv169 => h6 ⟨hv9.trans hv89.symm, hv89.trans hv169.symm⟩)
      cases hv1 : c 1 with
      | false =>
        have hv337 : c 337 = true := forceTrue _ (fun hv337 => h3 ⟨hv1.trans hv169.symm, hv169.trans hv337.symm⟩)
        have hv173 : c 173 = false := forceFalse _ (fun hv173 => h5 ⟨hv9.trans hv173.symm, hv173.trans hv337.symm⟩)
        cases hv189 : c 189 with
        | false =>
          have hv205 : c 205 = true := forceTrue _ (fun hv205 => h13 ⟨hv173.trans hv189.symm, hv189.trans hv205.symm⟩)
          have hv73 : c 73 = false := forceFalse _ (fun hv73 => h15 ⟨hv73.trans hv205.symm, hv205.trans hv337.symm⟩)
          have hv121 : c 121 = true := forceTrue _ (fun hv121 => h16 ⟨hv73.trans hv121.symm, hv121.trans hv169.symm⟩)
          have hv233 : c 233 = false := forceFalse _ (fun hv233 => h9 ⟨hv9.trans hv121.symm, hv121.trans hv233.symm⟩)
          have hv153 : c 153 = true := forceTrue _ (fun hv153 => h17 ⟨hv73.trans hv153.symm, hv153.trans hv233.symm⟩)
          have hv297 : c 297 = false := forceFalse _ (fun hv297 => h10 ⟨hv9.trans hv153.symm, hv153.trans hv297.symm⟩)
          have hv149 : c 149 = true := forceTrue _ (fun hv149 => h1 ⟨hv1.trans hv149.symm, hv149.trans hv297.symm⟩)
          have hv289 : c 289 = false := forceFalse _ (fun hv289 => h4 ⟨hv9.trans hv149.symm, hv149.trans hv289.symm⟩)
          exact h23 ⟨hv89.trans hv121.symm, hv121.trans hv153.symm⟩
        | true =>
          have hv369 : c 369 = false := forceFalse _ (fun hv369 => h7 ⟨hv9.trans hv189.symm, hv189.trans hv369.symm⟩)
          have hv41 : c 41 = false := forceFalse _ (fun hv41 => h18 ⟨hv41.trans hv189.symm, hv189.trans hv337.symm⟩)
          have hv205 : c 205 = true := forceTrue _ (fun hv205 => h19 ⟨hv41.trans hv205.symm, hv205.trans hv369.symm⟩)
          have hv73 : c 73 = false := forceFalse _ (fun hv73 => h15 ⟨hv73.trans hv205.symm, hv205.trans hv337.symm⟩)
          have hv121 : c 121 = true := forceTrue _ (fun hv121 => h16 ⟨hv73.trans hv121.symm, hv121.trans hv169.symm⟩)
          have hv233 : c 233 = false := forceFalse _ (fun hv233 => h9 ⟨hv9.trans hv121.symm, hv121.trans hv233.symm⟩)
          have hv153 : c 153 = true := forceTrue _ (fun hv153 => h17 ⟨hv73.trans hv153.symm, hv153.trans hv233.symm⟩)
          have hv297 : c 297 = false := forceFalse _ (fun hv297 => h10 ⟨hv9.trans hv153.symm, hv153.trans hv297.symm⟩)
          have hv149 : c 149 = true := forceTrue _ (fun hv149 => h1 ⟨hv1.trans hv149.symm, hv149.trans hv297.symm⟩)
          have hv289 : c 289 = false := forceFalse _ (fun hv289 => h4 ⟨hv9.trans hv149.symm, hv149.trans hv289.symm⟩)
          have hv229 : c 229 = false := forceFalse _ (fun hv229 => h12 ⟨hv149.trans hv189.symm, hv189.trans hv229.symm⟩)
          exact h23 ⟨hv89.trans hv121.symm, hv121.trans hv153.symm⟩
      | true =>
        have hv17 : c 17 = false := forceFalse _ (fun hv17 => h0 ⟨hv1.trans hv9.symm, hv9.trans hv17.symm⟩)
        have hv177 : c 177 = false := forceFalse _ (fun hv177 => h2 ⟨hv1.trans hv89.symm, hv89.trans hv177.symm⟩)
        have hv337 : c 337 = true := forceTrue _ (fun hv337 => h28 ⟨hv17.trans hv177.symm, hv177.trans hv337.symm⟩)
        have hv173 : c 173 = false := forceFalse _ (fun hv173 => h5 ⟨hv9.trans hv173.symm, hv173.trans hv337.symm⟩)
        cases hv189 : c 189 with
        | false =>
          have hv205 : c 205 = true := forceTrue _ (fun hv205 => h13 ⟨hv173.trans hv189.symm, hv189.trans hv205.symm⟩)
          have hv73 : c 73 = false := forceFalse _ (fun hv73 => h15 ⟨hv73.trans hv205.symm, hv205.trans hv337.symm⟩)
          have hv121 : c 121 = true := forceTrue _ (fun hv121 => h16 ⟨hv73.trans hv121.symm, hv121.trans hv169.symm⟩)
          have hv233 : c 233 = false := forceFalse _ (fun hv233 => h9 ⟨hv9.trans hv121.symm, hv121.trans hv233.symm⟩)
          have hv153 : c 153 = true := forceTrue _ (fun hv153 => h17 ⟨hv73.trans hv153.symm, hv153.trans hv233.symm⟩)
          have hv297 : c 297 = false := forceFalse _ (fun hv297 => h10 ⟨hv9.trans hv153.symm, hv153.trans hv297.symm⟩)
          exact h23 ⟨hv89.trans hv121.symm, hv121.trans hv153.symm⟩
        | true =>
          have hv369 : c 369 = false := forceFalse _ (fun hv369 => h7 ⟨hv9.trans hv189.symm, hv189.trans hv369.symm⟩)
          have hv41 : c 41 = false := forceFalse _ (fun hv41 => h18 ⟨hv41.trans hv189.symm, hv189.trans hv337.symm⟩)
          have hv205 : c 205 = true := forceTrue _ (fun hv205 => h19 ⟨hv41.trans hv205.symm, hv205.trans hv369.symm⟩)
          have hv73 : c 73 = false := forceFalse _ (fun hv73 => h15 ⟨hv73.trans hv205.symm, hv205.trans hv337.symm⟩)
          have hv121 : c 121 = true := forceTrue _ (fun hv121 => h16 ⟨hv73.trans hv121.symm, hv121.trans hv169.symm⟩)
          have hv233 : c 233 = false := forceFalse _ (fun hv233 => h9 ⟨hv9.trans hv121.symm, hv121.trans hv233.symm⟩)
          have hv153 : c 153 = true := forceTrue _ (fun hv153 => h17 ⟨hv73.trans hv153.symm, hv153.trans hv233.symm⟩)
          have hv297 : c 297 = false := forceFalse _ (fun hv297 => h10 ⟨hv9.trans hv153.symm, hv153.trans hv297.symm⟩)
          have hv289 : c 289 = false := forceFalse _ (fun hv289 => h21 ⟨hv89.trans hv189.symm, hv189.trans hv289.symm⟩)
          exact h23 ⟨hv89.trans hv121.symm, hv121.trans hv153.symm⟩

#print axioms anyColor
end PositiveOrder197
