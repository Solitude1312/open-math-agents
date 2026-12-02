import OMAReductions.R_erdos_132_R1
import Mathlib

namespace OMA.R_erdos_132_R1_H2_R3

open OMA.S_erdos_132 (rareDistances)
open scoped Classical

-- If some line or circle contains at least 1/q of the points, the number
-- of rare distances grows linearly. The coefficient may depend on q.
def H1 : Prop :=
  ∀ q : ℕ, 0 < q → ∃ C N : ℕ, ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)),
    N ≤ A.card → B ⊆ A → A.card ≤ q * B.card →
    (Collinear ℝ (B : Set (EuclideanSpace ℝ (Fin 2))) ∨
      ∃ o : EuclideanSpace ℝ (Fin 2), ∃ r : ℝ, ∀ b ∈ B, dist b o = r) →
    A.card ≤ C * (rareDistances A).card

-- Only the configurations with uniformly small line and circle sections
-- require another argument; the cutoff q may depend on the requested k.
def H2 : Prop :=
  ∀ k : ℕ, ∃ q N : ℕ, 0 < q ∧
    ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ A.card →
    (A.offDiag.image (fun p => dist p.1 p.2)).card + 2 ≤ A.card / 2 + k →
    (∀ B ⊆ A, (Collinear ℝ (B : Set (EuclideanSpace ℝ (Fin 2))) ∨
      ∃ o : EuclideanSpace ℝ (Fin 2), ∃ r : ℝ, ∀ b ∈ B, dist b o = r) →
      q * B.card < A.card) →
    k ≤ (rareDistances A).card

theorem main : H1 → H2 → OMA.R_erdos_132_R1.H2 := by
  intro rich sparse k
  obtain ⟨q, N, hq, hs⟩ := sparse k
  obtain ⟨C, M, hr⟩ := rich q hq
  refine ⟨max (max N M) (C*k+1), ?_⟩
  intro A hsize hd
  have hN : N ≤ A.card := (le_max_left N M).trans ((le_max_left _ _).trans hsize)
  have hM : M ≤ A.card := (le_max_right N M).trans ((le_max_left _ _).trans hsize)
  have hlarge : C*k+1 ≤ A.card := (le_max_right _ _).trans hsize
  by_contra! hlow
  apply hlow.not_ge
  apply hs A hN hd
  intro B hB hgeometry
  by_contra! hdense
  have h := hr A B hM hB hdense hgeometry
  have hu := Nat.mul_le_mul_left C hlow.le
  omega

end OMA.R_erdos_132_R1_H2_R3
