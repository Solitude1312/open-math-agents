import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consecutive-product quotients in Erdős problem 686

The first theorem proves the bounded recurrence criterion for two consecutive
factors stated in Left to Solve reduction Erdos686.erdos_686.R1.H2.R1, H1.
The proof works directly with integers and uses Vieta descent. The other
sections give the fixed-parameter residue classes and their counting law,
and exclude 4 and 25 at lengths 2, 4, 6, 8, and 10. At length 10 the
exclusion even allows overlapping blocks.
-/

namespace Erdos686SquareQuotients

private def step (s : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (2 * s * z.1 - z.2, z.1)

private def onConic (s x y : ℤ) : Prop :=
  x ^ 2 + y ^ 2 - 2 * s * x * y = 1

private lemma step_preserves (s x y : ℤ) (h : onConic s x y) :
    onConic s (2 * s * x - y) x := by
  unfold onConic at *
  linear_combination h

private lemma descend (s : ℤ) (a : ℕ) (b : ℤ) (hb : 0 ≤ b) (hba : b < a)
    (h : onConic s a b) :
    ∃ j < a, (step s)^[j] (1, 0) = ((a : ℤ), b) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases hb0 : b = 0
    · subst b
      have hsq : (a : ℤ) ^ 2 = 1 := by simpa [onConic] using h
      have ha : a = 1 := by
        rcases sq_eq_one_iff.mp hsq with hp | hm <;> omega
      subst a
      exact ⟨0, by decide, rfl⟩
    · let c : ℤ := 2 * s * b - a
      have ha : 0 < (a : ℤ) := by omega
      have hb1 : 1 ≤ b := by omega
      have prod : a * c = b ^ 2 - 1 := by
        dsimp [c]
        unfold onConic at h
        linear_combination -h
      have hc : 0 ≤ c := by
        by_contra! hc
        have neg := mul_neg_of_pos_of_neg ha hc
        nlinarith only [prod, neg, sq_nonneg (b - 1), hb1]
      have hcb : c < b := by
        by_contra! hcb
        have h₁ := mul_le_mul_of_nonneg_left hcb ha.le
        have h₂ := mul_le_mul_of_nonneg_right hba.le hb
        nlinarith only [prod, h₁, h₂]
      have hnext : onConic s b c := by
        dsimp [c]
        unfold onConic at *
        linear_combination h
      have cast_b : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
      obtain ⟨j, hj, hjval⟩ := ih b.toNat (by omega) c hc (by omega)
        (by simpa only [cast_b] using hnext)
      refine ⟨j + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply', hjval]
      simp only [step, cast_b, c, sub_sub_cancel]

private lemma iterate_properties (s : ℤ) (hs : 3 ≤ s) (j : ℕ) :
    let z := (step s)^[j] (1, 0)
    0 ≤ z.2 ∧ z.2 < z.1 ∧ onConic s z.1 z.2 ∧ Odd (z.1 + z.2) ∧
      (j = 0 ∨ 2 * s ≤ z.1) := by
  induction j with
  | zero =>
    change (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < 1 ∧ onConic s 1 0 ∧ Odd (1 + 0 : ℤ) ∧ _
    exact ⟨by decide, by decide, by simp [onConic], ⟨0, by decide⟩, Or.inl rfl⟩
  | succ j ih =>
    let z := (step s)^[j] (1, 0)
    obtain ⟨hy, hyx, hinv, ⟨w, hw⟩, _⟩ := ih
    change 0 ≤ z.2 at hy
    change z.2 < z.1 at hyx
    change z.1 + z.2 = 2 * w + 1 at hw
    rw [Function.iterate_succ_apply']
    change 0 ≤ z.1 ∧ z.1 < 2 * s * z.1 - z.2 ∧
      onConic s (2 * s * z.1 - z.2) z.1 ∧ Odd (2 * s * z.1 - z.2 + z.1) ∧ _
    have hx : 1 ≤ z.1 := by omega
    have grow := mul_nonneg (by omega : 0 ≤ 2 * s - 2) (by omega : 0 ≤ z.1 - 1)
    refine ⟨by omega, by nlinarith only [grow, hs, hx, hyx], step_preserves _ _ _ hinv,
      ⟨s * z.1 - z.2 + w, ?_⟩, Or.inr ?_⟩
    · linear_combination hw
    · change 2 * s ≤ 2 * s * z.1 - z.2
      nlinarith only [grow, hx, hyx]

/-- All integer square quotients for two disjoint blocks of length two.
Both indices in the recurrence test are strictly smaller than the square root. -/
theorem length_two_iff :
    ∀ a : ℕ, 2 ≤ a →
    ((∃ n m : ℕ, n + 2 ≤ m ∧ a ^ 2 * (n + 1) * (n + 2) = (m + 1) * (m + 2)) ↔
      ∃ n < a, ∃ j < a,
        ((fun z : ℤ × ℤ => (2 * (2 * (n : ℤ) + 3) * z.1 - z.2, z.1))^[j] (1, 0)).1 = a) := by
  intro a ha
  have ha' : 2 ≤ (a : ℤ) := by exact_mod_cast ha
  constructor
  · rintro ⟨n, m, _, heq⟩
    let s : ℤ := 2 * n + 3
    let t : ℤ := 2 * m + 3
    let b : ℤ := s * a - t
    have hs : 3 ≤ s := by dsimp [s]; omega
    have ht : 0 < t := by dsimp [t]; omega
    have hcast : (a : ℤ) ^ 2 * (n + 1) * (n + 2) = (m + 1) * (m + 2) := by
      exact_mod_cast heq
    have pell : t ^ 2 - (s ^ 2 - 1) * (a : ℤ) ^ 2 = 1 := by
      dsimp [s, t]
      linear_combination -4 * hcast
    have prod : b * (s * a + t) = (a : ℤ) ^ 2 - 1 := by
      dsimp [b]
      linear_combination -pell
    have hsum : (a : ℤ) < s * a + t := by
      nlinarith only [mul_nonneg (by omega : 0 ≤ s - 1) (by omega : 0 ≤ (a : ℤ)), ht]
    have hb : 0 < b := by
      by_contra! hn
      have hneg := mul_nonpos_of_nonpos_of_nonneg hn (by omega : 0 ≤ s * a + t)
      nlinarith only [hneg, prod, sq_nonneg ((a : ℤ) - 1), ha']
    have hba : b < a := by
      by_contra! hc
      have h₁ := mul_le_mul_of_nonneg_right hc (by omega : 0 ≤ s * a + t)
      have h₂ := mul_le_mul_of_nonneg_left hsum.le (by omega : 0 ≤ (a : ℤ))
      nlinarith only [h₁, h₂, prod]
    have hsa : s < a := by
      by_contra! hle
      have h₁ := mul_le_mul_of_nonneg_right (by omega : 1 ≤ b) (by omega : 0 ≤ s * a + t)
      have h₂ := mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ (a : ℤ))
      nlinarith only [h₁, h₂, prod, ht]
    have hinv : onConic s a b := by
      dsimp [onConic, b]
      linear_combination pell
    obtain ⟨j, hj, hpair⟩ := descend s a b hb.le hba hinv
    exact ⟨n, by dsimp [s] at hsa; omega, j, hj, congrArg Prod.fst hpair⟩
  · rintro ⟨n, _, j, _, hjval⟩
    let s : ℤ := 2 * n + 3
    let z := (step s)^[j] (1, 0)
    let b := z.2
    have hs : 3 ≤ s := by dsimp [s]; omega
    have hx : z.1 = a := hjval
    obtain ⟨hb, hba, hinv, hodd, hlarge⟩ := iterate_properties s hs j
    change b < z.1 at hba
    change onConic s z.1 b at hinv
    change Odd (z.1 + b) at hodd
    change j = 0 ∨ 2 * s ≤ z.1 at hlarge
    rw [hx] at hba hinv hodd hlarge
    have large : 2 * s ≤ a := hlarge.resolve_left (by
      rintro rfl
      change (1 : ℤ) = a at hx
      omega)
    let t := s * (a : ℤ) - b
    have ht : s + 4 ≤ t := by
      dsimp [t]
      nlinarith only [mul_nonneg (by omega : 0 ≤ s - 1) (by omega : 0 ≤ (a : ℤ) - 4),
        hba, hs]
    obtain ⟨w, hw⟩ := hodd
    have htodd : Odd t := by
      refine ⟨((n : ℤ) + 1) * a - b + w, ?_⟩
      dsimp [t, s]
      linear_combination hw
    obtain ⟨d, hd⟩ := htodd
    let m := (d - 1).toNat
    have hm : (m : ℤ) = d - 1 := Int.toNat_of_nonneg (by omega)
    have ht' : t = 2 * (m : ℤ) + 3 := by omega
    have pell : t ^ 2 - (s ^ 2 - 1) * (a : ℤ) ^ 2 = 1 := by
      dsimp [t]
      unfold onConic at hinv
      linear_combination hinv
    rw [ht'] at pell
    dsimp [s] at pell ht
    refine ⟨n, m, by omega, ?_⟩
    exact_mod_cast (show (a : ℤ) ^ 2 * (n + 1) * (n + 2) = (m + 1) * (m + 2) by
      nlinarith only [pell])

/-- The two target squares fail the length-two test. -/
theorem no_two_term_ratio (n m s : ℕ) (hs : s = 2 ∨ s = 5) (hm : n + 2 ≤ m) :
    s ^ 2 * (n + 1) * (n + 2) ≠ (m + 1) * (m + 2) := by
  intro heq
  obtain ⟨r, hr, j, hj, h⟩ := (length_two_iff s (by omega)).mp ⟨n, m, hm, heq⟩
  rcases hs with rfl | rfl <;> interval_cases r <;> interval_cases j <;>
    norm_num [Function.iterate_succ_apply'] at h

/-- A square quotient of two four-term products has root greater than the
quadratic n² + 5n + 5 attached to the smaller block. -/
theorem four_ratio_bound (n m s : ℕ) (hs : 2 ≤ s)
    (h : (m+1)*(m+2)*(m+3)*(m+4) = s^2 * ((n+1)*(n+2)*(n+3)*(n+4))) :
    n^2 + 5*n + 5 < s := by
  let x := (n : ℤ)^2 + 5*n + 5
  let y := (m : ℤ)^2 + 5*m + 5
  have hs' : 2 ≤ (s : ℤ) := by exact_mod_cast hs
  have hy : 0 < y := by dsimp [y]; positivity
  have hx : 0 < x := by dsimp [x]; positivity
  have hcast : ((m : ℤ)+1)*(m+2)*(m+3)*(m+4) =
      (s : ℤ)^2 * ((n+1)*(n+2)*(n+3)*(n+4)) := by exact_mod_cast h
  have prod : (s*x-y)*(s*x+y) = (s : ℤ)^2-1 := by
    dsimp [x, y]
    linear_combination -hcast
  have hsum : 0 ≤ (s : ℤ)*x+y := by positivity
  have hdiff : 1 ≤ (s : ℤ)*x-y := by
    by_contra! hu
    have neg := mul_nonpos_of_nonpos_of_nonneg (by omega : (s : ℤ)*x-y ≤ 0) hsum
    nlinarith only [prod, neg, sq_nonneg ((s : ℤ)-1), hs']
  have hle := mul_le_mul_of_nonneg_right hdiff hsum
  have hxs : x < s := by
    by_contra! hxs
    have hmul := mul_le_mul_of_nonneg_left hxs (by omega : 0 ≤ (s : ℤ))
    nlinarith only [prod, hle, hmul, hy]
  dsimp [x] at hxs
  exact_mod_cast hxs

theorem no_four_term_ratio (n m s : ℕ) (hs : s = 2 ∨ s = 5) :
    (m+1)*(m+2)*(m+3)*(m+4) ≠ s^2 * ((n+1)*(n+2)*(n+3)*(n+4)) := by
  intro h
  have := four_ratio_bound n m s (by omega) h
  omega

end Erdos686SquareQuotients

namespace Erdos686Six

/-- Product of six consecutive positive integers, beginning at `n + 1`. -/
def block (n : ℕ) : ℕ :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)

private def F (t : ℤ) := (t^2 - 1) * (t^2 - 9) * (t^2 - 25)
private def A (t : ℤ) := 2*t^3 - 35*t
private def D (t : ℤ) := 189*t^2 + 900

private lemma center (n : ℕ) : F (2 * (n : ℤ) + 7) = 64 * (block n : ℤ) := by
  simp only [F, block, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  ring

private lemma square_identity (t : ℤ) : (A t)^2 = 4 * F t + D t := by
  unfold A F D
  ring

private lemma A_pos (t : ℤ) (ht : 7 ≤ t) : 0 < A t := by
  have h : 49 ≤ t^2 := by nlinarith [sq_nonneg (t - 7)]
  unfold A
  nlinarith only [mul_pos (show 0 < t by omega) (show 0 < 2*t^2 - 35 by omega)]

private lemma bounded_input {s x y : ℤ} (hs : 2 ≤ s) (hx : 7 ≤ x) (hxy : x ≤ y)
    (heq : F y = s^2 * F x) : x < 100*s ∧ y < s*x := by
  have hx0 : 0 ≤ x := by omega
  have hy0 : 0 ≤ y := by omega
  have hs0 : 0 < s := by omega
  have hs_sq : 1 < s^2 := by nlinarith [sq_nonneg (s-2)]
  have hxsq : 49 ≤ x^2 := by nlinarith [sq_nonneg (x-7)]
  have hxy_sq : x^2 ≤ y^2 := pow_le_pow_left₀ hx0 hxy 2
  have hscale : y < s*x := by
    by_contra! hcontra
    have hsxy : (s*x)^2 ≤ y^2 := pow_le_pow_left₀ (mul_nonneg hs0.le hx0) hcontra 2
    have hfirst : s^2*(x^2 - 1) < y^2-1 := by
      nlinarith only [hsxy, hs_sq]
    have hscaled : s^2 * F x < F y := by
      unfold F
      calc
        s^2 * ((x^2-1)*(x^2-9)*(x^2-25))
            = (s^2*(x^2-1))*(x^2-9)*(x^2-25) := by ring
        _ < (y^2-1)*(x^2-9)*(x^2-25) := by
          exact mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_right hfirst (by omega)) (by omega)
        _ ≤ (y^2-1)*(y^2-9)*(y^2-25) := by
          gcongr <;> first | omega | exact mul_nonneg (by omega) (by omega)
    omega
  have hdy : D y < s^2 * D x := by
    have hsq := pow_le_pow_left₀ hy0 hscale.le 2
    unfold D
    nlinarith only [hsq, hs_sq]
  have hA_x := A_pos x hx
  have hA_y := A_pos y (by omega)
  have hsA : 0 < s * A x := mul_pos hs0 hA_x
  have hdiff : (s*A x)^2 - (A y)^2 = s^2*D x - D y := by
    rw [mul_pow, square_identity, square_identity, heq]
    ring
  have hA_lt : A y < s*A x := by
    by_contra! hcontra
    have hsq := pow_le_pow_left₀ hsA.le hcontra 2
    omega
  have hgap : 1 ≤ s*A x - A y := by omega
  have hnonneg : 0 ≤ s*A x + A y := by omega
  have hprod := mul_le_mul_of_nonneg_right hgap hnonneg
  have hDy_pos : 0 < D y := by dsimp [D]; positivity
  have hbound : A x < s*D x := by
    by_contra! hc
    have hmul := mul_le_mul_of_nonneg_left hc hs0.le
    nlinarith only [hmul, hprod, hdiff, hDy_pos, hA_y]
  refine ⟨?_, hscale⟩
  by_contra! hcontra
  have hlarge : 200 ≤ x := by omega
  have hr : 90 ≤ x^2 := by nlinarith [sq_nonneg (x-200)]
  unfold A D at hbound
  nlinarith only [hbound,
    mul_nonneg (show 0 ≤ x - 100*s by omega) (sq_nonneg x),
    mul_nonneg hs0.le (show 0 ≤ x^2-90 by omega),
    mul_nonneg (show 0 ≤ s-1 by omega) (sq_nonneg x),
    mul_nonneg hx0 (show 0 ≤ x-35 by omega)]

private lemma block_strict : StrictMono block := by
  intro i j hij
  unfold block
  gcongr

/-- An effective bound on both endpoints for every square ratio of six-term products.
The intervals are allowed to overlap. -/
theorem six_ratio_bounds (n m s : ℕ) (hs : 2 ≤ s) (h : block m = s^2 * block n) :
    2*n+7 < 100*s ∧ 2*m+7 < s*(2*n+7) := by
  have hnm : n ≤ m := by
    by_contra! hm
    have hlt := block_strict hm
    have hge := Nat.le_mul_of_pos_left (block n) (show 0 < s^2 by positivity)
    omega
  have heqZ : (block m : ℤ) = (s : ℤ)^2 * (block n : ℤ) := by exact_mod_cast h
  have hF : F (2*(m:ℤ)+7) = (s:ℤ)^2 * F (2*(n:ℤ)+7) := by
    rw [center, center, heqZ]
    ring
  have hsZ : (2 : ℤ) ≤ s := by exact_mod_cast hs
  obtain ⟨h₁, h₂⟩ := bounded_input hsZ (x := 2*(n:ℤ)+7) (by omega)
    (y := 2*(m:ℤ)+7) (by omega) hF
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

/-- Bisection between two candidate indices. Its own correctness is unnecessary for
the finite certificate, since the adjacent inequalities are checked directly. -/
private def bisect (target : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if block mid ≤ target then bisect target fuel mid hi
    else bisect target fuel lo mid

private def smallCertificate (s n : ℕ) : Bool :=
  let target := s^2 * block n
  let lo := bisect target 9 0 512
  decide ((s = 2 ∧ n = 1 ∧ target = block 2) ∨ (block lo < target ∧ target < block (lo+1)))

private lemma checked_small :
    (∀ n : Fin 250, smallCertificate 2 n = true ∧ smallCertificate 5 n = true) := by
  set_option maxRecDepth 4000 in
  decide

/-- Among all blocks of length six, ratio 4 occurs only for the overlapping starts
2 and 3, and ratio 25 never occurs. -/
theorem classify_six (n m s : ℕ) (hs : s = 2 ∨ s = 5) :
    block m = s^2 * block n ↔ s = 2 ∧ n = 1 ∧ m = 2 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  case refine_2 =>
    rintro ⟨rfl, rfl, rfl⟩
    decide
  have hs2 : 2 ≤ s := by rcases hs with rfl | rfl <;> decide
  have hbound := (six_ratio_bounds n m s hs2 heq).1
  have hn : n < 250 := by rcases hs with rfl | rfl <;> omega
  have hc : smallCertificate s n = true := by
    obtain ⟨h2,h5⟩ := checked_small ⟨n, hn⟩
    rcases hs with rfl | rfl
    · exact h2
    · exact h5
  simp only [smallCertificate, decide_eq_true_eq] at hc
  rcases hc with ⟨hs',hn',he⟩ | ⟨hleft, hright⟩
  · exact ⟨hs', hn', block_strict.injective (heq.trans he)⟩
  · let lo := bisect (s^2 * block n) 9 0 512
    by_cases hg : m ≤ lo
    · have hle := block_strict.monotone hg
      change block lo < _ at hleft
      omega
    · have hle := block_strict.monotone (show lo+1 ≤ m by omega)
      change _ < block (lo+1) at hright
      omega

/-- Disjoint blocks of length six have neither ratio 4 nor ratio 25. -/
theorem no_six_term_ratio (n m s : ℕ) (hs : s = 2 ∨ s = 5) (hm : n+6 ≤ m) :
    block m ≠ s^2 * block n := by
  intro h
  obtain ⟨_, hn, hM⟩ := (classify_six n m s hs).mp h
  omega


end Erdos686Six

namespace Erdos686Fixed

open Finset

/-- Product of the integers from m + 1 to m + k. -/
def block (k m : ℕ) : ℕ := ∏ i ∈ Icc 1 k, (m + i)

theorem block_pos (k m : ℕ) : 0 < block k m := by
  exact Finset.prod_pos fun i hi => by have := (mem_Icc.mp hi).1; omega

theorem block_strictMono {k : ℕ} (hk : 0 < k) : StrictMono (block k) := by
  intro a b hab
  apply Finset.prod_lt_prod_of_nonempty
  · intro i hi
    have := (mem_Icc.mp hi).1
    omega
  · intro i _
    exact Nat.add_lt_add_right hab i
  · exact ⟨1, mem_Icc.mpr ⟨by omega, hk⟩⟩

private theorem block_modEq {a b d : ℕ} (h : a ≡ b [MOD d]) (k : ℕ) :
    block k a ≡ block k b [MOD d] :=
  Nat.ModEq.prod fun i _ => h.add_right i

/-- The residues of numerator starts that give an integer quotient. -/
def residues (n k : ℕ) : Finset ℕ :=
  (range (block k n)).filter fun r => block k n ∣ block k r

private theorem divisibility_iff {a b d : ℕ} (h : a ≡ b [MOD d]) (k : ℕ) :
    d ∣ block k a ↔ d ∣ block k b := by
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h₀ => (block_modEq h k).symm.trans h₀, (block_modEq h k).trans⟩

theorem residue_test (n k m : ℕ) :
    m % block k n ∈ residues n k ↔ block k n ∣ block k m := by
  simp only [residues, mem_filter, mem_range, Nat.mod_lt _ (block_pos k n), true_and]
  exact divisibility_iff (Nat.mod_modEq m (block k n)) k

theorem residues_nonempty (n k : ℕ) : (residues n k).Nonempty :=
  ⟨_, (residue_test n k n).mpr dvd_rfl⟩

theorem rational_quotient_iff (n k m y : ℕ) :
    (y : ℚ) = (block k m : ℚ) / (block k n : ℚ) ↔
      block k m = block k n * y := by
  rw [eq_div_iff (by exact_mod_cast (block_pos k n).ne')]
  norm_cast
  rw [mul_comm, eq_comm]

/-- The whole represented set is given by finitely many progressions in the
start variable and their explicit product quotients. -/
theorem represented_iff (n k y : ℕ) :
    (∃ m ≥ n + k, (y : ℚ) = (block k m : ℚ) / (block k n : ℚ)) ↔
      ∃ r ∈ residues n k, ∃ t : ℕ, n + k ≤ r + t * block k n ∧
        y = block k (r + t * block k n) / block k n := by
  constructor
  · rintro ⟨m, hm, he⟩
    have he' := (rational_quotient_iff n k m y).mp he
    have hrec : m % block k n + m / block k n * block k n = m := by
      simpa [mul_comm] using Nat.mod_add_div m (block k n)
    refine ⟨_, (residue_test n k m).mpr ⟨y, he'⟩, m / block k n, hm.trans_eq hrec.symm, ?_⟩
    rw [hrec, he', Nat.mul_div_cancel_left _ (block_pos k n)]
  · rintro ⟨r, hr, t, ht, rfl⟩
    let m := r + t * block k n
    have hr' := (mem_filter.mp hr).2
    have hcon : m ≡ r [MOD block k n] := by simp [m, Nat.ModEq]
    have hdvd := (divisibility_iff hcon k).mpr hr'
    refine ⟨m, ht, (rational_quotient_iff n k m _).mpr ?_⟩
    simpa [Nat.mul_comm] using (Nat.div_mul_cancel hdvd).symm

private theorem block_eq_ascFactorial (k m : ℕ) :
    block k m = (m + 1).ascFactorial k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block, Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
    change block k m * (m + (k + 1)) = _
    rw [ih, Nat.ascFactorial_succ]
    ring

private theorem power_bounds (k m : ℕ) :
    (m + 1)^k ≤ block k m ∧ block k m ≤ (m + k)^k := by
  rw [block_eq_ascFactorial]
  exact ⟨Nat.pow_succ_le_ascFactorial _ _, Nat.ascFactorial_le_pow_add _ _⟩

/-- Indices of the distinct integral values at most X. -/
def starts (n k X : ℕ) : Finset ℕ :=
  (range (Nat.nthRoot k (block k n * X))).filter fun m =>
    n + k ≤ m ∧ block k n ∣ block k m ∧ block k m ≤ block k n * X

def values (n k X : ℕ) : Finset ℕ :=
  (starts n k X).image fun m => block k m / block k n

theorem mem_values_iff {n k X y : ℕ} (hk : 0 < k) :
    y ∈ values n k X ↔ y ≤ X ∧
      ∃ m ≥ n + k, (y : ℚ) = (block k m : ℚ) / (block k n : ℚ) := by
  constructor
  · rintro hy
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hy
    obtain ⟨hmlo, hd, hmhi⟩ := (mem_filter.mp hm).2
    have he : block k m = block k n * (block k m / block k n) := by
      simpa [Nat.mul_comm] using (Nat.div_mul_cancel hd).symm
    refine ⟨?_, m, hmlo, (rational_quotient_iff n k m _).mpr he⟩
    exact (Nat.le_of_mul_le_mul_left (he ▸ hmhi) (block_pos k n))
  · rintro ⟨hy, m, hmlo, he⟩
    have he' := (rational_quotient_iff n k m y).mp he
    have hb : block k m ≤ block k n * X := he' ▸ Nat.mul_le_mul_left _ hy
    have hroot := (Nat.le_nthRoot_iff hk.ne').mpr ((power_bounds k m).1.trans hb)
    refine mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_range.mpr (by omega), hmlo, ⟨y, he'⟩, hb⟩, ?_⟩
    rw [he', Nat.mul_div_cancel_left _ (block_pos k n)]

private theorem card_values {n k X : ℕ} (hk : 0 < k) :
    (values n k X).card = (starts n k X).card := by
  apply Finset.card_image_iff.mpr
  intro i hi j hj he
  have hi' := (mem_filter.mp hi).2.2.1
  have hj' := (mem_filter.mp hj).2.2.1
  apply (block_strictMono hk).injective
  simpa only [Nat.div_mul_cancel hi', Nat.div_mul_cancel hj'] using
    congrArg (· * block k n) he

private theorem count_periodic {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (B : ℕ) :
    Nat.count p B = B / d * Nat.count p d + Nat.count p (B % d) := by
  have hadd (a b : ℕ) :
      Nat.count p (a + b * d) = Nat.count p a + Nat.count p (b * d) := by
    rw [Nat.count_add']
    apply congrArg (· + Nat.count p (b * d))
    exact le_antisymm (Nat.count_mono_left fun x _ => (hp.nat_mul b x).mp)
      (Nat.count_mono_left fun x _ => (hp.nat_mul b x).mpr)
  have hmul (t : ℕ) : Nat.count p (t * d) = t * Nat.count p d := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul, add_comm (t*d) d, hadd, ih, Nat.succ_mul, add_comm]
  calc
    Nat.count p B = Nat.count p (B % d + (B / d) * d) :=
      congrArg _ (by simpa [mul_comm] using (Nat.mod_add_div B d).symm)
    _ = _ := by rw [hadd, hmul, add_comm]

/-- With B the integer kth root of D*X and s the number of admissible residues,
the count of distinct represented integers up to X differs from (B/D)*s
by at most a constant depending only on n and k. Division here is in ℕ. -/
theorem counting_bounds (n k X : ℕ) (hk : 0 < k) :
    let D := block k n
    let B := Nat.nthRoot k (D * X)
    let s := (residues n k).card
    let A := (values n k X).card
    B / D * s ≤ A + n + 2 * k ∧ A ≤ B / D * s + D := by
  dsimp only
  let D := block k n
  let B := Nat.nthRoot k (D * X)
  let p : ℕ → Prop := fun m => D ∣ block k m
  let _ : DecidablePred p := fun m => inferInstanceAs (Decidable (D ∣ block k m))
  let S := (range B).filter p
  have hp : Function.Periodic p D := fun m =>
    propext (divisibility_iff (show m + D ≡ m [MOD D] by simp [Nat.ModEq]) k)
  have hs : Nat.count p D = (residues n k).card := Nat.count_eq_card_filter_range p D
  have hc : S.card = B / D * (residues n k).card + Nat.count p (B % D) := by
    rw [← hs, ← count_periodic hp, Nat.count_eq_card_filter_range]
  have hsub : starts n k X ⊆ S := by
    intro m hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.2.1⟩
  have badsub : S \ starts n k X ⊆ range (n + k) ∪ Ico (B - k) B := by
    intro m hm
    obtain ⟨hmS, hnot⟩ := mem_sdiff.mp hm
    obtain ⟨hmB, hd⟩ := mem_filter.mp hmS
    have hlt : m < B := mem_range.mp hmB
    by_cases hsmall : m < n + k
    · exact mem_union_left _ (mem_range.mpr hsmall)
    · apply mem_union_right
      apply mem_Ico.mpr
      refine ⟨?_, hlt⟩
      by_contra! hneg
      have hmk : m + k ≤ B := by omega
      have hpow : (m + k)^k ≤ D * X := (Nat.le_nthRoot_iff hk.ne').mp hmk
      exact hnot <| mem_filter.mpr ⟨hmB, by omega, hd, (power_bounds k m).2.trans hpow⟩
  have hbad : (S \ starts n k X).card ≤ n + k + k := calc
    _ ≤ (range (n+k) ∪ Ico (B-k) B).card := card_le_card badsub
    _ ≤ _ := (card_union_le _ _).trans <| by simp [Nat.card_Ico]; omega
  have hrem : Nat.count p (B % D) ≤ D :=
    (Nat.count_le p).trans (Nat.mod_lt _ (block_pos k n)).le
  have hcard := card_sdiff_add_card_eq_card hsub
  have hle := card_le_card hsub
  rw [card_values hk]
  change B / D * _ ≤ _ ∧ _ ≤ B / D * _ + D
  omega

/-- An explicit uniform error bound for the number of distinct quotients. -/
theorem counting_error (n k X : ℕ) (hk : 0 < k) :
    let D := block k n
    let s := (residues n k).card
    |((values n k X).card : ℝ) -
        (((D : ℝ) * X) ^ ((k : ℝ)⁻¹) / D) * s| ≤ (D : ℝ) + n + 2 * k := by
  let D := block k n
  let s := (residues n k).card
  let B := Nat.nthRoot k (D * X)
  let q := B / D
  let R := ((D : ℝ) * X) ^ ((k : ℝ)⁻¹)
  let A := (values n k X).card
  change |(A : ℝ) - (R / D) * s| ≤ (D : ℝ) + n + 2 * k
  have hD : 0 < D := block_pos k n
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hR : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  have hpow : R ^ k = (D : ℝ) * X := Real.rpow_inv_natCast_pow (by positivity) hk.ne'
  have hB₁ : (B : ℝ) ≤ R := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg B) hR hk.ne').mp
    rw [hpow]
    exact_mod_cast (Nat.pow_nthRoot_le (n := k) (a := D*X) (.inl hk.ne'))
  have hB₂ : R < (B : ℝ) + 1 := by
    apply (pow_lt_pow_iff_left₀ hR (by positivity) hk.ne').mp
    rw [hpow]
    exact_mod_cast Nat.lt_pow_nthRoot_add_one hk.ne' (D * X)
  have hq₁ : (q : ℝ) ≤ R / D := by
    apply (le_div_iff₀ hDr).mpr
    have : q * D ≤ B := Nat.div_mul_le_self B D
    exact le_trans (by exact_mod_cast this) hB₁
  have hq₂ : R / D ≤ (q : ℝ) + 1 := by
    apply (div_le_iff₀ hDr).mpr
    have h : B + 1 ≤ (q + 1) * D := by
      simpa [q, Nat.mul_comm] using (Nat.lt_mul_div_succ B hD)
    exact hB₂.le.trans (by exact_mod_cast h)
  have hsmall : (s : ℝ) ≤ D := by
    have : s ≤ D := by simpa [s, residues, D] using
      (Finset.card_filter_le (range D) (fun r => D ∣ block k r))
    exact_mod_cast this
  obtain ⟨hl, hu⟩ := counting_bounds n k X hk
  have hl' : (q : ℝ) * s ≤ (A : ℝ) + n + 2 * k := by exact_mod_cast hl
  have hu' : (A : ℝ) ≤ (q : ℝ) * s + D := by exact_mod_cast hu
  have hm₁ := mul_le_mul_of_nonneg_right hq₁ (Nat.cast_nonneg (α := ℝ) s)
  have hm₂ := mul_le_mul_of_nonneg_right hq₂ (Nat.cast_nonneg (α := ℝ) s)
  apply abs_le.mpr
  constructor
  · linarith
  · linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]

end Erdos686Fixed


namespace Erdos686Eight

private def F (n : ℕ) : ℤ :=
  (n + 1 : ℤ) * (n + 2 : ℤ) * (n + 3 : ℤ) * (n + 4 : ℤ) *
    (n + 5 : ℤ) * (n + 6 : ℤ) * (n + 7 : ℤ) * (n + 8 : ℤ)

private def Q (n : ℕ) : ℤ :=
  (n : ℤ)^4 + 18*(n : ℤ)^3 + 111*(n : ℤ)^2 + 270*(n : ℤ) + 204

private def D (n : ℕ) : ℤ := 16*(2*(n : ℤ) + 9)^2

private theorem identity (n : ℕ) : Q n ^ 2 = F n + D n := by unfold F Q D; ring

private theorem Qpos (n : ℕ) : 0 < Q n := by unfold Q; positivity

private theorem gap (n s : ℕ) (hn : 9 ≤ n) (hs : 1 ≤ s) (hs' : s ≤ 5) :
    ((s : ℤ) * Q n - 1) ^ 2 < (s : ℤ)^2 * F n ∧ (s : ℤ)^2 * F n < ((s : ℤ) * Q n)^2 := by
  have hD : 0 < D n := by unfold D; positivity
  have hsz : (0 : ℤ) < s := by exact_mod_cast hs
  have hid := congrArg (fun z : ℤ => (s : ℤ)^2 * z) (identity n)
  have margin : (s : ℤ)^2 * D n + 1 < 2 * (s : ℤ) * Q n := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hn
    interval_cases s <;> apply sub_pos.mp <;> unfold D Q <;> push_cast <;> ring_nf <;> positivity
  constructor
  · nlinarith only [hid, margin]
  · nlinarith only [hid, mul_pos (sq_pos_of_pos hsz) hD]

private theorem of_square_gap {x y : ℤ} (hy : 0 ≤ y) (h : (x-1)^2 < y^2) : x ≤ y := by
  by_contra! hyx
  have := mul_nonneg (show 0 ≤ x-1-y by omega) (show 0 ≤ x-1+y by omega)
  nlinarith only [this, h]

/-- Neither 4 nor 25 is the ratio of two disjoint increasing blocks of eight. -/
theorem no_ratio (s n m : ℕ) (hs : s = 2 ∨ s = 5) (hm : n + 8 ≤ m) :
    F m ≠ (s : ℤ)^2 * F n := by
  intro heq
  have hs1 : 1 ≤ s := by omega
  have hs5 : s ≤ 5 := by omega
  have hn : 9 ≤ n := by
    by_contra! hn
    have small : 25 * F n < F (n+8) := by interval_cases n <;> decide
    have mono : F (n+8) ≤ F m := by unfold F; gcongr
    have hs2 : (s : ℤ)^2 ≤ 25 := by rcases hs with rfl|rfl <;> decide
    have fn0 : 0 ≤ F n := by unfold F; positivity
    linarith only [mul_le_mul_of_nonneg_right hs2 fn0, small, mono, heq]
  have gm := gap m 1 (by omega) (by decide) (by decide)
  norm_num only [Nat.cast_one, one_pow, one_mul] at gm
  have gn := gap n s hn hs1 hs5
  rw [heq] at gm
  have hsq : Q m = (s : ℤ) * Q n := by
    have hpos : 0 ≤ (s : ℤ)*Q n := mul_nonneg (Int.natCast_nonneg s) (Qpos n).le
    exact le_antisymm (of_square_gap hpos (gm.1.trans gn.2))
      (of_square_gap (Qpos m).le (gn.1.trans gm.2))
  have hD : D m = (s : ℤ)^2 * D n := by
    have hid := congrArg (fun z : ℤ => (s : ℤ)^2 * z) (identity n)
    have hid' := identity m
    rw [hsq, heq] at hid'
    nlinarith only [hid, hid']
  have hxy : 2*(m : ℤ)+9 = (s : ℤ)*(2*(n : ℤ)+9) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    unfold D at hD
    nlinarith only [hD]
  rcases hs with rfl | rfl
  · omega
  · have hmn : m = 5*n+18 := by omega
    subst m
    unfold Q at hsq
    push_cast at hsq
    ring_nf at hsq
    nlinarith [sq_nonneg (n : ℤ), pow_nonneg (Int.natCast_nonneg n) 3, pow_nonneg (Int.natCast_nonneg n) 4]

/-- The site writes the value using rational division and the interval of indices 1 through 8. -/
theorem no_ratio_Icc (s n m : ℕ) (hs : s = 2 ∨ s = 5) (hm : n + 8 ≤ m) :
    (s : ℚ)^2 ≠ (∏ i ∈ Finset.Icc 1 8, (m + i : ℕ)) / (∏ i ∈ Finset.Icc 1 8, (n + i : ℕ) : ℚ) := by
  have intForm := no_ratio s n m hs hm
  intro h
  norm_num [Finset.prod_Icc_succ_top, Finset.Icc_self, Finset.prod_singleton] at h
  unfold F at intForm
  apply intForm
  apply (Int.cast_inj (α := ℚ)).mp
  push_cast
  rw [eq_div_iff (by positivity)] at h
  linarith only [h]

end Erdos686Eight


namespace Erdos686Ten

/-- The product of the ten integers immediately following `t`. -/
def block (t : ℕ) : ℕ :=
  (t+1)*(t+2)*(t+3)*(t+4)*(t+5)*(t+6)*(t+7)*(t+8)*(t+9)*(t+10)

private def center (t : ℕ) : ℤ := 2*(t : ℤ) + 11
private def H (x : ℤ) : ℤ := 8*x^5 - 660*x^3 + 7887*x
private def D (x : ℤ) : ℤ := 649000*x^4 - 5457375*x^2 + 57153600

private theorem near_square (t : ℕ) :
    H (center t)^2 = 65536*(block t : ℤ) + D (center t) := by
  unfold H D center block
  push_cast
  ring

private lemma H_pos (t : ℕ) : 0 < H (center t) := by
  unfold H center
  ring_nf
  positivity

private lemma D_pos (t : ℕ) : 0 < D (center t) := by
  unfold D center
  ring_nf
  positivity

private lemma H_odd (t : ℕ) : ∃ z : ℤ, H (center t) = 2*z+1 := by
  refine ⟨4*(center t)^5 - 330*(center t)^3 + 7887*(t : ℤ) + 43378, ?_⟩
  unfold H center
  ring

/-- The scaled square root is less than one third below the odd integer `H`. -/
private lemma gap (t : ℕ) (ht : 100000 ≤ t) :
    (3*H (center t)-1)^2 < 9 * (65536*(block t : ℤ)) ∧
      9 * (65536*(block t : ℤ)) < (3*H (center t))^2 := by
  have margin : 9*D (center t)+1 < 6*H (center t) := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    apply sub_pos.mp
    unfold D H center
    push_cast
    ring_nf
    positivity
  constructor
  · nlinarith only [near_square t, margin]
  · nlinarith only [near_square t, D_pos t]

private lemma squares_lt {a b : ℤ} (hb : 0 ≤ b) (hsq : a^2 < b^2) : a < b := by
  by_contra! h
  have hprod := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+b by omega)
  nlinarith only [hsq, hprod]

/-- If every numerator factor is at least twice the corresponding denominator, the ratio is at least 1024. -/
private lemma ratio_at_least_1024 {n m : ℕ} (h : 2*n+10 ≤ m) :
    1024*block n ≤ block m := by
  calc
    _ = (2*(n+1))*(2*(n+2))*(2*(n+3))*(2*(n+4))*(2*(n+5))*
        (2*(n+6))*(2*(n+7))*(2*(n+8))*(2*(n+9))*(2*(n+10)) := by unfold block; ring
    _ ≤ _ := by unfold block; gcongr <;> omega

private lemma D_mono {n m : ℕ} (h : n ≤ m) : D (center n) ≤ D (center m) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  apply sub_nonneg.mp
  unfold D center
  push_cast
  ring_nf
  positivity

private lemma D_double (n : ℕ) (hn : 100000 ≤ n) :
    D (center (2*n+10)) < 25 * D (center n) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  apply sub_pos.mp
  unfold D center
  push_cast
  ring_nf
  positivity

/-- For large n, even overlapping blocks of length ten have neither ratio. -/
theorem no_large (n m s : ℕ) (hn : 100000 ≤ n) (hs : s = 2 ∨ s = 5) :
    block m ≠ s^2 * block n := by
  intro heq
  have hsposNat : 0 < s := by omega
  have hnm : n ≤ m := by
    by_contra! hmn
    have hlt : block m < block n := by unfold block; gcongr
    have hle := Nat.le_mul_of_pos_left (block n) (pow_pos hsposNat 2)
    omega
  have hzi : (block m : ℤ) = (s : ℤ)^2 * (block n : ℤ) := by exact_mod_cast heq
  have hspos : (0 : ℤ) < s := by rcases hs with rfl|rfl <;> decide
  have hs2 : (0 : ℤ) < (s : ℤ)^2 := sq_pos_of_pos hspos
  have gm := gap m (by omega)
  have gn := gap n hn
  have hlow : 3*H (center m)-1 < (s : ℤ)*(3*H (center n)) := by
    apply squares_lt (le_of_lt (mul_pos hspos (mul_pos (by decide) (H_pos n))))
    calc
      _ < 9 * (65536*(block m : ℤ)) := gm.1
      _ = (s : ℤ)^2 * (9 * (65536*(block n : ℤ))) := by rw [hzi]; ring
      _ < (s : ℤ)^2 * (3*H (center n))^2 := mul_lt_mul_of_pos_left gn.2 hs2
      _ = _ := by ring
  have hhigh : (s : ℤ)*(3*H (center n)-1) < 3*H (center m) := by
    apply squares_lt (le_of_lt (mul_pos (by decide) (H_pos m)))
    calc
      _ = (s : ℤ)^2 * (3*H (center n)-1)^2 := by ring
      _ < (s : ℤ)^2 * (9 * (65536*(block n : ℤ))) := mul_lt_mul_of_pos_left gn.1 hs2
      _ = 9 * (65536*(block m : ℤ)) := by rw [hzi]; ring
      _ < _ := gm.2
  obtain ⟨a, ha⟩ := H_odd m
  obtain ⟨b, hb⟩ := H_odd n
  rcases hs with rfl | rfl
  · norm_num only [Nat.cast_ofNat] at hlow hhigh
    omega
  · norm_num only [Nat.cast_ofNat] at hlow hhigh hzi
    have hH : H (center m) = 5*H (center n) := by omega
    have hD : D (center m) = 25 * D (center n) := by
      have h := near_square m
      rw [hH, hzi] at h
      nlinarith only [h, near_square n]
    have hbound : m ≤ 2*n+10 := by
      by_contra! h
      have big := ratio_at_least_1024 (show 2*n+10 ≤ m by omega)
      rw [heq] at big
      have hpos : 0 < block n := by unfold block; positivity
      omega
    exact (not_le_of_gt ((D_mono hbound).trans_lt (D_double n hn))) hD.ge

end Erdos686Ten



namespace Erdos686Ten

set_option exponentiation.threshold 105001

private lemma block_modEq (q n : ℕ) : block n ≡ block (n%q) [MOD q] := by
  have hn : n ≡ n%q [MOD q] := by simp [Nat.ModEq]
  unfold block
  have ht (i : ℕ) : n+i ≡ n%q+i [MOD q] := hn.add_right i
  exact ((((((((((ht 1).mul (ht 2)).mul (ht 3)).mul (ht 4)).mul (ht 5)).mul (ht 6)).mul (ht 7)).mul (ht 8)).mul (ht 9)).mul (ht 10))

/-- Bit `j` of `image` represents an attainable product residue, and bit `i` of
`allowed` represents a possible denominator start modulo `period`. -/
private structure ModCert where
  period : ℕ
  image : ℕ
  allowed : ℕ

private def validates (N : ℕ) (c : ModCert) : Bool :=
  decide (0 < c.period ∧ 105000 < c.period * 2^12) &&
  ((List.range c.period).all fun b => c.image.testBit (block b % c.period)) &&
  ((List.range c.period).all fun a =>
    !(c.image.testBit ((N * block a) % c.period)) || c.allowed.testBit a)

private lemma valid_bits {N n m : ℕ} {c : ModCert}
    (hc : validates N c = true) (h : block m = N * block n) :
    105000 < c.period * 2^12 ∧ c.allowed.testBit (n % c.period) = true := by
  simp only [validates, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hq, hb⟩, himage⟩, hallowed⟩ := hc
  have hi := himage (m%c.period) (List.mem_range.mpr (Nat.mod_lt _ hq))
  have ha := hallowed (n%c.period) (List.mem_range.mpr (Nat.mod_lt _ hq))
  have ht : (N * block (n%c.period)) % c.period = block (m%c.period) % c.period := calc
    _ = (N * block n) % c.period := ((block_modEq c.period n).mul_left N).symm
    _ = block m % c.period := by rw [h]
    _ = _ := block_modEq c.period m
  exact ⟨hb, by simpa [ht, hi] using ha⟩

/-- Repeat a one-period bit mask `2^d` times by doubling its length. -/
private def tile (q mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | d + 1 =>
    let prev := tile q mask d
    prev ||| (prev <<< (q * 2^d))

private lemma tile_bit (q mask d n : ℕ) (hn : n < q*2^d)
    (h : mask.testBit (n%q) = true) : (tile q mask d).testBit n = true := by
  induction d generalizing n with
  | zero =>
    have hsmall : n < q := by simpa using hn
    simpa [tile, Nat.mod_eq_of_lt hsmall] using h
  | succ d ih =>
    have hend : n < q*2^d + q*2^d := by
      simpa only [pow_succ, Nat.mul_two, Nat.mul_add] using hn
    change (tile q mask d ||| ((tile q mask d) <<< (q*2^d))).testBit n = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases hsmall : n < q*2^d
    · exact Or.inl (ih n hsmall h)
    · right
      have hle : q*2^d ≤ n := by omega
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
      refine ⟨by simpa using hle, ih (n-q*2^d) (by omega) ?_⟩
      have hmod : (n-q*2^d)%q = n%q := by
        calc
          (n-q*2^d)%q = ((n-q*2^d) + q*2^d)%q := by simp
          _ = n%q := congrArg (· % q) (Nat.sub_add_cancel hle)
      simpa only [hmod] using h

/-- The intersection of all admissible denominator masks, restricted to `0..105000`. -/
private def common : List ModCert → ℕ
  | [] => 2^105001-1
  | c :: cs => tile c.period c.allowed 12 &&& common cs

private lemma common_contains {N n m : ℕ} (cs : List ModCert)
    (hn : n ≤ 105000) (h : block m = N * block n)
    (hvalid : cs.all (validates N) = true) : (common cs).testBit n = true := by
  induction cs with
  | nil =>
    change (2^105001-1 : ℕ).testBit n = true
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  | cons c cs ih =>
    rw [List.all_cons, Bool.and_eq_true] at hvalid
    obtain ⟨hb, ha⟩ := valid_bits hvalid.1 h
    have ht := tile_bit c.period c.allowed 12 n (by omega) ha
    simp [common, ht, ih hvalid.2]


private def cert2 : List ModCert := [
  ⟨137, 55155298340723794246100767910439910713513, 174147476763103497549763221770857905913905⟩,
  ⟨103, 5082549550226435252407161214697, 10134706261371418113054091649050⟩,
  ⟨139, 159266612525380275340816845150088049207761, 696292390552949585577051559447334500853816⟩,
  ⟨101, 921698452037695435397029469739, 2533637870244911240887094222890⟩,
  ⟨71, 253241418078417994127, 2359473650415867874370⟩,
  ⟨73, 2416598446111487262889, 9440286382466951063841⟩,
  ⟨47, 13237721548421, 140669075343617⟩,
  ⟨67, 18622987000693716835, 147520367090211228421⟩,
  ⟨59, 468959621156325677, 575906851917510688⟩,
  ⟨31, 148128013, 2146451521⟩,
  ⟨191, 743654654318416238760502732162329542760973499212049488105, 3136077972166998418987354591862036602030411731749732232844⟩]

private def cert5 : List ModCert := [
  ⟨53, 567567469786003, 9000602223902722⟩,
  ⟨103, 5082549550226435252407161214697, 10137513140308633481163720444165⟩,
  ⟨131, 1245827195368128191599899397328654672323, 2720015875586663829222108089134628339732⟩,
  ⟨113, 5193907439329747073735936975673655, 10375878939069967121512567367286820⟩,
  ⟨97, 199000944018881156871225487, 158323461333660118286160907300⟩,
  ⟨107, 101691063367982906189524893725829, 162123649873537936337301403617060⟩,
  ⟨71, 253241418078417994127, 2359455394648587359234⟩,
  ⟨37, 69842576165, 137340422178⟩,
  ⟨149, 596436642009185815658354148312755370612249621, 713240220584410986449145070388282977773693134⟩,
  ⟨61, 216314024732674951, 2304753978653576225⟩]


set_option maxRecDepth 4096 in
private lemma checked4 : cert2.all (validates 4) = true ∧ common cert2 = 0 := by
  decide

set_option maxRecDepth 4096 in
private lemma checked25 : cert5.all (validates 25) = true ∧ common cert5 = 0 := by
  decide

/-- Below the stated bound, the two equations are impossible even when the blocks overlap. -/
theorem no_small (n m s : ℕ) (hn : n ≤ 105000) (hs : s = 2 ∨ s = 5) :
    block m ≠ s^2 * block n := by
  intro h
  rcases hs with rfl | rfl
  · have hh := common_contains cert2 hn (N := 4) h checked4.1
    simp [checked4.2] at hh
  · have hh := common_contains cert5 hn (N := 25) h checked25.1
    simp [checked25.2] at hh

/-- Neither square ratio occurs for ten-term blocks, even if they overlap. -/
theorem no_ten_term_ratio (n m s : ℕ) (hs : s = 2 ∨ s = 5) :
    block m ≠ s^2 * block n := by
  by_cases small : n ≤ 105000
  · exact no_small n m s small hs
  · exact no_large n m s (by omega) hs

end Erdos686Ten

namespace Erdos686SquareQuotients

/-- The ten-term exclusion in the same rational-product notation as the
problem statement. No separation assumption on the two intervals is needed. -/
theorem ten_term_rational (n m s : ℕ) (hs : s = 2 ∨ s = 5) :
    (s : ℚ)^2 ≠ (Erdos686Fixed.block 10 m : ℚ) / (Erdos686Fixed.block 10 n : ℚ) := by
  intro h
  have heq := (Erdos686Fixed.rational_quotient_iff n 10 m (s^2)).mp (by exact_mod_cast h)
  apply Erdos686Ten.no_ten_term_ratio n m s hs
  have expand (t : ℕ) : Erdos686Fixed.block 10 t = Erdos686Ten.block t := by
    norm_num [Erdos686Fixed.block, Erdos686Ten.block, Finset.prod_Icc_succ_top]
  simpa only [expand, mul_comm (Erdos686Ten.block n)] using heq

/-- A single rational statement for the five even lengths addressed here. -/
theorem no_square_ratios_at_even_lengths (n m k s : ℕ)
    (hk : k ∈ ({2, 4, 6, 8, 10} : Finset ℕ)) (hs : s = 2 ∨ s = 5) (hm : n + k ≤ m) :
    (s : ℚ)^2 ≠ (Erdos686Fixed.block k m : ℚ) / (Erdos686Fixed.block k n : ℚ) := by
  intro h
  have heq := (Erdos686Fixed.rational_quotient_iff n k m (s^2)).mp (by exact_mod_cast h)
  have heq' : Erdos686Fixed.block k m = s^2 * Erdos686Fixed.block k n := by
    simpa only [mul_comm (Erdos686Fixed.block k n)] using heq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · apply no_two_term_ratio n m s hs hm
    norm_num [Erdos686Fixed.block, Finset.prod_Icc_succ_top] at heq'
    simpa only [Nat.mul_assoc] using heq'.symm
  · apply no_four_term_ratio n m s hs
    simpa [Erdos686Fixed.block, Finset.prod_Icc_succ_top] using heq'
  · apply Erdos686Six.no_six_term_ratio n m s hs hm
    simpa [Erdos686Fixed.block, Erdos686Six.block, Finset.prod_Icc_succ_top] using heq'
  · apply Erdos686Eight.no_ratio_Icc s n m hs hm
    simpa [Erdos686Fixed.block, Nat.cast_prod] using h
  · exact ten_term_rational n m s hs h

#print axioms length_two_iff
#print axioms Erdos686Six.six_ratio_bounds
#print axioms Erdos686Six.classify_six
#print axioms ten_term_rational
#print axioms no_square_ratios_at_even_lengths
#print axioms Erdos686Fixed.represented_iff
#print axioms Erdos686Fixed.mem_values_iff
#print axioms Erdos686Fixed.counting_error

end Erdos686SquareQuotients
