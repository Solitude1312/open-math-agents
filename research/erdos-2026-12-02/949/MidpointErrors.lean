import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Erdos949Interpolation

open Cardinal

universe u

/-- A set together with all of its pairwise sums, including doubles, avoids S. -/
def Admissible {V : Type u} [Add V] (S A : Set V) : Prop :=
  (∀ x ∈ A, x ∉ S) ∧ ∀ x ∈ A, ∀ y ∈ A, x + y ∉ S

/-- Blue midpoints with two red endpoints at a fixed displacement. -/
def midpointErrors {V : Type u} [AddCommGroup V] (S : Set V) (h : V) : Set V :=
  {x | x ∉ S ∧ x - h ∈ S ∧ x + h ∈ S}

theorem midpointErrors_admissible {V : Type u} [AddCommGroup V] {S : Set V}
    (hs : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (h : V) :
    Admissible S (midpointErrors S h) := by
  refine ⟨fun x hx => hx.1, ?_⟩
  intro x hx y hy
  have hsum := hs _ hx.2.2 _ hy.2.1
  rwa [show x + h + (y - h) = x + y by abel] at hsum

theorem midpointErrors_small {V : Type u} [AddCommGroup V] {S : Set V}
    {κ : Cardinal.{u}} (hs : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hno : ∀ A : Set V, Admissible S A → #A < κ) (h : V) :
    #(midpointErrors S h) < κ :=
  hno _ (midpointErrors_admissible hs h)

/-- Failure of at least one node of the entire level-m dyadic interpolation grid. -/
def gridErrors (S : Set ℝ) (a : ℝ) (m : ℕ) : Set ℝ :=
  {z | z ∈ S ∧ z + a ∈ S ∧
    ∃ j : ℕ, j ≤ 2 ^ m ∧ z + (j : ℝ) * a / 2 ^ m ∉ S}

theorem gridErrors_small {S : Set ℝ} {κ : Cardinal} (hκ : ℵ₀ ≤ κ)
    (hmid : ∀ h : ℝ, #(midpointErrors S h) < κ) (m : ℕ) (a : ℝ) :
    #(gridErrors S a m) < κ := by
  induction m generalizing a with
  | zero =>
    have hempty : gridErrors S a 0 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨h0, h1, j, hj, hbad⟩ := hz
      simp only [pow_zero] at hj
      interval_cases j <;> simp_all
    simpa [hempty] using (aleph0_pos.trans_le hκ)
  | succ m ih =>
    let half := a / 2
    let tr : ℝ → ℝ := fun z => z + half
    have htr : Function.Injective tr := fun _ _ h => add_right_cancel h
    have hshift (T : Set ℝ) (hT : #T < κ) : #(tr ⁻¹' T) < κ :=
      (mk_preimage_of_injective tr T htr).trans_lt hT
    have hunion {A B : Set ℝ} (hA : #A < κ) (hB : #B < κ) : #(A ∪ B : Set ℝ) < κ :=
      (mk_union_le A B).trans_lt (add_lt_of_lt hκ hA hB)
    apply lt_of_le_of_lt (mk_le_mk_of_subset (t :=
      (tr ⁻¹' midpointErrors S half) ∪ (gridErrors S half m ∪ tr ⁻¹' gridErrors S half m)) ?_)
    · exact hunion (hshift _ (hmid _)) (hunion (ih half) (hshift _ (ih half)))
    · intro z hz
      obtain ⟨h0, h1, j, hj, hbad⟩ := hz
      change (tr z ∈ midpointErrors S half) ∨
        (z ∈ gridErrors S half m ∨ tr z ∈ gridErrors S half m)
      by_cases hc : z + half ∈ S
      · right
        by_cases hleft : j ≤ 2 ^ m
        · left
          refine ⟨h0, hc, j, hleft, ?_⟩
          convert hbad using 2
          dsimp [half]
          rw [pow_succ]
          ring
        · right
          have hi : 2 ^ m ≤ j := le_of_not_ge hleft
          have hlen : j - 2 ^ m ≤ 2 ^ m := by
            rw [pow_succ] at hj
            omega
          refine ⟨hc, ?_, j - 2 ^ m, hlen, ?_⟩
          · simpa only [show tr z + half = z + a by dsimp [tr, half]; ring] using h1
          · change z + half + ((j - 2 ^ m : ℕ) : ℝ) * half / 2 ^ m ∉ S
            rw [Nat.cast_sub hi]
            push_cast
            convert hbad using 2
            dsimp [half]
            rw [pow_succ]
            field_simp
            ring
      · left
        refine ⟨hc, ?_, ?_⟩
        · simpa [tr] using h0
        · simpa only [show tr z + half = z + a by dsimp [tr, half]; ring] using h1

/-- The same small exceptional set controls every dyadic grid point at the specified level. -/
theorem vertex_interpolation {S : Set ℝ} {κ : Cardinal} (hκ : ℵ₀ ≤ κ)
    (hs : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hno : ∀ A : Set ℝ, Admissible S A → #A < κ) (a : ℝ) (m : ℕ) :
    ∃ E : Set ℝ, #E < κ ∧ ∀ z ∉ E, z ∈ S → z + a ∈ S →
      ∀ j : ℕ, j ≤ 2 ^ m → z + (j : ℝ) * a / 2 ^ m ∈ S := by
  refine ⟨gridErrors S a m, gridErrors_small hκ (midpointErrors_small hs hno) m a, ?_⟩
  intro z hz hz₀ hz₁ j hj
  by_contra h
  exact hz ⟨hz₀, hz₁, j, hj, h⟩

end Erdos949Interpolation

#print axioms Erdos949Interpolation.vertex_interpolation
