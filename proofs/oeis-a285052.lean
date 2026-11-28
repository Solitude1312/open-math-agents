import OMAStatements.S_oeis_a285052

/-!
# Idempotent triples in the multiplication table modulo n

The idempotent power of a product is the product of the two idempotent
powers. On each prime-power component an idempotent is either zero or one.
Thus each distinct prime dividing the modulus supplies four choices, two
for each ordered pair of factors.

Source: https://oeis.org/A285052. Credit: @Solitude1312
-/

open OMA.S_oeis_a285052

namespace OMA.IdempotentTriples

private lemma product_coordinate {n : ℕ} {a b u v w : ZMod n}
    (hu : idempotentPower a u) (hv : idempotentPower b v)
    (hw : idempotentPower (a * b) w) : w = u * v := by
  obtain ⟨hu, i, hi, hui⟩ := hu
  obtain ⟨hv, j, hj, hvj⟩ := hv
  obtain ⟨hw, k, hk, hwk⟩ := hw
  calc
    w = w ^ (i * j) := (hw.pow_eq (Nat.mul_ne_zero hi.ne' hj.ne')).symm
    _ = (a * b) ^ (k * (i * j)) := by rw [← hwk, pow_mul (a * b) k (i * j)]
    _ = a ^ (i * (k * j)) * b ^ (j * (k * i)) := by
      rw [mul_pow]
      congr 2 <;> ring
    _ = u * v := by
      rw [pow_mul a i (k * j), pow_mul b j (k * i), hui, hvj, hu.pow_eq (Nat.mul_ne_zero hk.ne' hj.ne'),
        hv.pow_eq (Nat.mul_ne_zero hk.ne' hi.ne')]

private lemma mem_triples {n : ℕ} (u v w : ZMod n) :
    (u, v, w) ∈ triples n ↔ IsIdempotentElem u ∧ IsIdempotentElem v ∧ w = u * v := by
  constructor
  · rintro ⟨a, b, ha, hb, hc⟩
    exact ⟨ha.1, hb.1, product_coordinate ha hb hc⟩
  · rintro ⟨hu, hv, rfl⟩
    exact ⟨u, v, ⟨hu, 1, by decide, pow_one _⟩, ⟨hv, 1, by decide, pow_one _⟩,
      ⟨hu.mul hv, 1, by decide, pow_one _⟩⟩

private lemma triple_count (n : ℕ) :
    Nat.card (triples n) = Nat.card {x : ZMod n // IsIdempotentElem x} ^ 2 := by
  let E := {x : ZMod n // IsIdempotentElem x}
  let equiv : (triples n) ≃ E × E := {
    toFun := fun t =>
      let h := (mem_triples t.1.1 t.1.2.1 t.1.2.2).mp t.2
      (⟨t.1.1, h.1⟩, ⟨t.1.2.1, h.2.1⟩)
    invFun := fun x =>
      ⟨(x.1.val, x.2.val, x.1.val * x.2.val),
        (mem_triples _ _ _).mpr ⟨x.1.prop, x.2.prop, rfl⟩⟩
    left_inv := by
      rintro ⟨⟨u, v, w⟩, h⟩
      apply Subtype.ext
      obtain ⟨_, _, rfl⟩ := (mem_triples u v w).mp h
      rfl
    right_inv := fun _ => rfl }
  simpa only [Nat.card_prod, pow_two, E] using Nat.card_congr equiv

private lemma prime_power_values {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (x : ZMod (p ^ d)) (hx : IsIdempotentElem x) : x = 0 ∨ x = 1 := by
  let _ : NeZero (p ^ d) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases h : p ∣ x.val
  · left
    have hz := (ZMod.natCast_eq_zero_iff (x.val ^ d) (p ^ d)).mpr
      (pow_dvd_pow_of_dvd h d)
    simpa only [Nat.cast_pow, ZMod.natCast_zmod_val, hx.pow_eq hd.ne'] using hz
  · right
    have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hd).mpr h
    rw [ZMod.natCast_zmod_val] at hu
    exact (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp hx

private lemma prime_power_count {p d : ℕ} (hp : p.Prime) (hd : 0 < d) :
    Nat.card {x : ZMod (p ^ d) // IsIdempotentElem x} = 2 := by
  classical
  let _ : Fact (1 < p ^ d) := ⟨one_lt_pow₀ hp.one_lt hd.ne'⟩
  let equiv : Bool ≃ {x : ZMod (p ^ d) // IsIdempotentElem x} := {
    toFun := fun b => if b then ⟨1, .one⟩ else ⟨0, .zero⟩
    invFun := fun x => decide (x.val = 1)
    left_inv := by intro b; cases b <;> simp
    right_inv := by
      rintro ⟨x, hx⟩
      rcases prime_power_values hp hd x hx with rfl | rfl <;> simp }
  simpa using (Nat.card_congr equiv).symm

lemma idempotent_count {n : ℕ} (hn : n ≠ 0) :
    Nat.card {x : ZMod n // IsIdempotentElem x} = 2 ^ n.primeFactors.card := by
  let e := ZMod.equivPi n hn
  let R (p : n.primeFactors) := ZMod ((p : ℕ) ^ n.factorization p)
  let equiv : {x : ZMod n // IsIdempotentElem x} ≃
      ((p : n.primeFactors) → {x : R p // IsIdempotentElem x}) := {
    toFun := fun x p => ⟨e x.val p, congrFun (x.prop.map e).eq p⟩
    invFun := fun f => ⟨e.symm (fun p => (f p).val),
      (show IsIdempotentElem (fun p => (f p).val) from funext fun p => (f p).prop.eq).map e.symm⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun f => funext fun p => Subtype.ext (congrFun (e.apply_symm_apply _) p) }
  rw [Nat.card_congr equiv, Nat.card_pi]
  have hcomponent (p : n.primeFactors) : Nat.card {x : R p // IsIdempotentElem x} = 2 := by
    have hp := Nat.prime_of_mem_primeFactors p.prop
    exact prime_power_count hp (hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors p.prop))
  simp [hcomponent]

end OMA.IdempotentTriples

theorem OMA.solution : type_of% @OMA.S_oeis_a285052.main := by
  intro n hn
  rw [OMA.IdempotentTriples.triple_count, OMA.IdempotentTriples.idempotent_count (by omega),
    ← pow_mul, mul_comm n.primeFactors.card 2, pow_mul]
  rfl
