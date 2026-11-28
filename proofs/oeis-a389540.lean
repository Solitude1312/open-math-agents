import OMAStatements.S_oeis_a389540

/-!
# Odd coefficients of OEIS A389540

Separate the linear term before reducing the substitution identity modulo
two. The reduced series satisfies F² = X - F. Frobenius then halves even
indices and excludes every odd index except one.

Source: https://oeis.org/A389540. Credit: @Solitude1312
-/

open PowerSeries

namespace OMA.SeriesParity

private lemma reduced_equation (A : PowerSeries ℤ) (h0 : A.constantCoeff = 0)
    (h1 : A.coeff 1 = 1) (h : PowerSeries.subst (2 * X - 2 * A) A = 2 * A ^ 2) :
    (A.map (Int.castRingHom (ZMod 2))) ^ 2 = X - A.map (Int.castRingHom (ZMod 2)) := by
  have hdvd : (X : PowerSeries ℤ) ^ 2 ∣ A - X := by
    apply X_pow_dvd_iff.mpr
    intro m hm
    interval_cases m <;> simp [coeff_X, coeff_zero_eq_constantCoeff, h0, h1]
  obtain ⟨B, hB⟩ := hdvd
  have hA : A = X + X ^ 2 * B := by linear_combination hB
  let D := X - A
  have hD : HasSubst (2 * D) := HasSubst.of_constantCoeff_zero (by
    change constantCoeff (2 * (X - A)) = 0
    simp [h0])
  have hsub : 2 * A ^ 2 = 2 * D + (2 * D) ^ 2 * PowerSeries.subst (2 * D) B := calc
    2 * A ^ 2 = PowerSeries.subst (2 * D) A := by simpa [D, mul_sub] using h.symm
    _ = PowerSeries.subst (2 * D) (X + X ^ 2 * B) := congrArg (PowerSeries.subst (2 * D)) hA
    _ = _ := by rw [subst_add hD, subst_mul hD, subst_pow hD, subst_X hD]
  have hcancel : A ^ 2 = D + 2 * D ^ 2 * PowerSeries.subst (2 * D) B := by
    have htwo : (2 : PowerSeries ℤ) ≠ 0 := by
      intro hz
      have hC : (C (2 : ℤ) : PowerSeries ℤ) = 0 := by simpa using hz
      have hc := congrArg (PowerSeries.constantCoeff (R := ℤ)) hC
      rw [constantCoeff_C, map_zero] at hc
      omega
    apply mul_left_cancel₀ htwo
    linear_combination hsub
  have mapped := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hcancel
  have htwo : PowerSeries.map (Int.castRingHom (ZMod 2)) (2 : PowerSeries ℤ) = 0 := by
    rw [show (2 : PowerSeries ℤ) = C (2 : ℤ) by simp, PowerSeries.map_C]
    rw [show (Int.castRingHom (ZMod 2)) 2 = 0 by decide, map_zero]
  simpa [D, htwo] using mapped

private lemma square_expands (F : PowerSeries (ZMod 2)) :
    F ^ 2 = PowerSeries.expand 2 (by decide) F := by
  have h := MvPowerSeries.map_frobenius_expand (f := F) 2 (by decide)
  simpa [PowerSeries.expand] using h.symm

private lemma parity_indices (F : PowerSeries (ZMod 2)) (hF : F ^ 2 = X - F) :
    ∀ n : ℕ, 1 ≤ n → (F.coeff n ≠ 0 ↔ ∃ k : ℕ, n = 2 ^ k) := by
  rw [square_expands] at hF
  have recur (n : ℕ) : F.coeff n = (if n = 1 then 1 else 0) -
      (if 2 ∣ n then F.coeff (n / 2) else 0) := by
    have hc := congrArg (PowerSeries.coeff (R := ZMod 2) n) hF
    rw [coeff_expand, map_sub, coeff_X] at hc
    linear_combination hc
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst n
      constructor
      · exact fun _ => ⟨0, by decide⟩
      · intro _
        rw [recur 1]
        norm_num
    by_cases hd : 2 ∣ n
    · obtain ⟨j, hj⟩ := hd
      have hlt : j < n := by omega
      have hjpos : 1 ≤ j := by omega
      have hrec := recur n
      rw [if_neg h1, if_pos (show 2 ∣ n from ⟨j, hj⟩), show n / 2 = j by omega,
        zero_sub] at hrec
      rw [hrec, neg_ne_zero, ih j hlt hjpos]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k + 1, by simpa [pow_succ, Nat.mul_comm] using hj⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => exact (h1 (by simpa using hk)).elim
        | succ k =>
          rw [pow_succ] at hk
          exact ⟨k, by omega⟩
    · rw [recur n, if_neg h1, if_neg hd, sub_self]
      constructor
      · exact fun h => (h rfl).elim
      · rintro ⟨k, hk⟩
        cases k with
        | zero => exact (h1 (by simpa using hk)).elim
        | succ k =>
          exact (hd ⟨2 ^ k, by simpa [pow_succ, Nat.mul_comm] using hk⟩).elim

lemma coefficients (A : PowerSeries ℤ) (h0 : A.constantCoeff = 0) (h1 : A.coeff 1 = 1)
    (h : PowerSeries.subst (2 * X - 2 * A) A = 2 * A ^ 2) (n : ℕ) (hn : 1 ≤ n) :
    Odd (A.coeff n) ↔ ∃ k : ℕ, n = 2 ^ k := by
  have hparity := parity_indices _ (reduced_equation A h0 h1 h) n hn
  rw [PowerSeries.coeff_map] at hparity
  change ((A.coeff n : ZMod 2) ≠ 0 ↔ _) at hparity
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] at hparity
  change (¬ (2 : ℤ) ∣ A.coeff n) ↔ _ at hparity
  rwa [← even_iff_two_dvd, Int.not_even_iff_odd] at hparity

end OMA.SeriesParity

theorem OMA.solution : type_of% @OMA.S_oeis_a389540.main := by
  exact OMA.SeriesParity.coefficients
