import FormalConjectures.ErdosProblems.«263»

open Filter
open scoped Topology

namespace OMA.R_Erdos263_erdos_263_parts_i_R2

-- The remaining obstruction is to control the positive increments of the
-- normalized partial product assuming that the reciprocal sum is rational.
def H1 : Prop :=
  ∀ b : ℕ → ℕ, (∀ n, 0 < b n) →
    Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1) →
    ¬ Irrational (∑' n, 1 / (b n : ℝ)) →
    let T := fun n : ℕ => ∏ i ∈ Finset.range n, (b i : ℝ) / (2 ^ 2 ^ i : ℕ)
    Tendsto (fun n => max (T (n+1) - T n) 0) atTop (𝓝 0)

-- Vanishing positive increments force a rational candidate into the
-- eventual pseudo-greedy recurrence, through its integer tail numerators.
def H2 : Prop :=
  ∀ b : ℕ → ℕ, (∀ n, 0 < b n) →
    Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1) →
    ¬ Irrational (∑' n, 1 / (b n : ℝ)) →
    let T := fun n : ℕ => ∏ i ∈ Finset.range n, (b i : ℝ) / (2 ^ 2 ^ i : ℕ)
    Tendsto (fun n => max (T (n+1) - T n) 0) atTop (𝓝 0) →
      ∀ᶠ n in atTop, b (n+1) = b n * (b n - 1) + 1

-- This last step concerns only the integer recurrence; it has no hypothesis
-- about the sum of reciprocals or the partial products.
def H3 : Prop :=
  ∀ b : ℕ → ℕ, (∀ n, 0 < b n) →
    (∀ᶠ n in atTop, b (n+1) = b n * (b n - 1) + 1) →
    ¬ Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1)

theorem main : H1 → H2 → H3 → type_of% @Erdos263.erdos_263.parts.i := by
  intro hinc hrec hescape
  refine ⟨fun n => by positivity, ?_, ?_⟩
  · exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).comp
      (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ)))
  · rintro b ⟨hb, ht⟩
    by_contra hrat
    exact hescape b hb (hrec b hb ht hrat (hinc b hb ht hrat)) ht

end OMA.R_Erdos263_erdos_263_parts_i_R2
