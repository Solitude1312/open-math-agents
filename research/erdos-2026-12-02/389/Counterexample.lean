import OMAReductions.R_Erdos389_erdos_389_R1_H1_R1

-- For n = 4 and k = 1 the tested block consists of 3 and 4.
-- Their prime factors are at most 3, but the comparison at 2 fails.
theorem OMA.disproof : ¬ (OMA.R_Erdos389_erdos_389_R1_H1_R1.H2) := by
  intro transfer
  have block : ∀ s : ℕ, 4 - 1 < 2*s → s ≤ 4 - 1 → ∀ p : ℕ,
      p.Prime → p ∣ 1+s → p ≤ max (4-1) (Nat.sqrt (4+2*1-1)) := by
    intro s hs hlt p hp hdiv
    have hcases : s = 2 ∨ s = 3 := by omega
    rcases hcases with rfl | rfl
    · have h := Nat.le_of_dvd (by decide : 0 < 1+2) hdiv
      exact le_trans h (le_max_left _ _)
    · have h := Nat.le_of_dvd (by decide : 0 < 1+3) hdiv
      have hn : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
      have : p ≤ 3 := by omega
      exact le_trans this (le_max_left _ _)
  have bad := transfer 4 1 (by decide) (by decide) block 2 (by decide)
    ((by decide : 2 ≤ 4 - 1).trans (le_max_left _ _))
  have hval : padicValNat 2 4 ≤ padicValNat 2 5 := by simpa using bad
  have h4 : padicValNat 2 4 = 2 := by
    change padicValNat 2 (2 ^ 2) = 2
    exact padicValNat.prime_pow 2
  rw [h4, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5)] at hval
  omega
