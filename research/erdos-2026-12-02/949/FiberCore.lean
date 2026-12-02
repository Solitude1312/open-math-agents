import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace Erdos949Core

/-- Normalized red fibers and their dyadic difference groups.
    The index n represents a positive integral multiple of one fixed direction. -/
structure Fibers where
  P : ℕ → Set ℝ
  L : ℕ → AddSubgroup ℝ
  anchor : ℕ → ℝ
  anchor_mem : ∀ n, anchor n ∈ P n
  diff_mem : ∀ {n x y}, x ∈ P n → y ∈ P n → x-y ∈ L n
  minimal : ∀ {n j}, (∀ x ∈ P n, ∀ y ∈ P n, x-y ∈ L j) → L n ≤ L j
  midpoint : ∀ {n x y}, x ∈ P n → y ∈ P n → (x+y)/2 ∈ P n
  disjoint : ∀ {n x}, 0 < n → x ∈ P n → x ∈ P (2*n) → False
  schur : ∀ {n m x}, 0 < n → 0 < m → x ∈ P n → x ∈ P m → x ∈ P (n+m) → False
  cover : ∀ {n k u w d}, 0 < n → 0 < k → u ∈ P n → w ∈ P (k*n) → d ∈ L n →
    (u+w)/2 + d ∈ P n ∨ (u+w)/2 + d ∈ P (2*n)

namespace Fibers
variable (F : Fibers)

def C (n : ℕ) : Set ℝ := {x | x - F.anchor n ∈ F.L n}

theorem inside {n x} (hx : x ∈ F.P n) : x ∈ F.C n :=
  F.diff_mem hx (F.anchor_mem n)

private theorem diffC {n x y} (hx : x ∈ F.C n) (hy : y ∈ F.C n) : x-y ∈ F.L n := by
  have h := (F.L n).sub_mem hx hy
  convert h using 1; dsimp [C] at *; ring

private theorem shiftC {n x d} (hx : x ∈ F.C n) (hd : d ∈ F.L n) : x+d ∈ F.C n := by
  change x+d-F.anchor n ∈ F.L n
  convert (F.L n).add_mem hx hd using 1; ring

private theorem coverC {n} (hn : 0 < n) {x} (hx : x ∈ F.C n) :
    x ∈ F.P n ∨ x ∈ F.P (2*n) := by
  have hw : F.anchor n ∈ F.P (1*n) := by simpa using F.anchor_mem n
  have h := F.cover hn (by decide : 0 < 1) (F.anchor_mem n) hw hx
  rwa [show (F.anchor n + F.anchor n)/2 + (x-F.anchor n) = x by ring] at h

private theorem growL {n} (hn : 0 < n) : F.L n ≤ F.L (2*n) := by
  classical
  intro d hd
  by_cases hex : ∃ w ∈ F.P (2*n), w ∉ F.C n
  · obtain ⟨w,hw,hwout⟩ := hex
    let u := F.anchor n
    let z := (u+w)/2
    have hzout : z ∉ F.C n := by
      intro hz
      have hh := (F.L n).add_mem hz hz
      apply hwout
      change w - F.anchor n ∈ F.L n
      convert hh using 1; dsimp [z,u]; ring
    have hzdout : z+d ∉ F.C n := by
      intro h
      have h' := F.shiftC h ((F.L n).neg_mem hd)
      apply hzout
      simpa using h'
    have h1 := F.cover hn (by decide : 0 < 2) (F.anchor_mem n) hw ((F.L n).zero_mem)
    have h2 := F.cover hn (by decide : 0 < 2) (F.anchor_mem n) hw hd
    have hz : z ∈ F.P (2*n) :=
      (show z ∈ F.P n ∨ z ∈ F.P (2*n) by simpa [z,u] using h1).resolve_left
        (fun h => hzout (F.inside h))
    have hzd : z+d ∈ F.P (2*n) := h2.resolve_left (fun h => hzdout (F.inside h))
    simpa using F.diff_mem hzd hz
  · let z := F.anchor (2*n)
    have hz : z ∈ F.P (2*n) := F.anchor_mem _
    have hzc : z ∈ F.C n := by
      by_contra h
      exact hex ⟨z,hz,h⟩
    by_contra hd'
    have hp : z+d ∈ F.P n := (F.coverC hn (F.shiftC hzc hd)).resolve_right
      (fun h => hd' (by simpa using F.diff_mem h hz))
    have hm : z+(-d) ∈ F.P n := (F.coverC hn (F.shiftC hzc ((F.L n).neg_mem hd))).resolve_right
      (fun h => hd' (by simpa using F.diff_mem hz h))
    apply F.disjoint hn _ hz
    convert F.midpoint hp hm using 1; ring

private theorem growC {n} (hn : 0 < n) : F.C n ⊆ F.C (2*n) := by
  let u := F.anchor n
  let w := F.anchor (2*n)
  let z := (u+w)/2
  have hz := F.cover hn (by decide : 0 < 2) (F.anchor_mem n) (F.anchor_mem (2*n)) ((F.L n).zero_mem)
  have hz' : z ∈ F.P n ∨ z ∈ F.P (2*n) := by simpa [z,u,w] using hz
  have a : u-w ∈ F.L (2*n) := by
    rcases hz' with h|h
    · have t := F.growL hn (F.diff_mem (F.anchor_mem n) h)
      convert (F.L (2*n)).add_mem t t using 1; dsimp [u,z,w]; ring
    · have t := F.diff_mem h (F.anchor_mem (2*n))
      convert (F.L (2*n)).add_mem t t using 1; dsimp [u,z,w]; ring
  intro x hx
  have t := (F.L (2*n)).add_mem (F.growL hn hx) a
  change x-w ∈ F.L (2*n)
  convert t using 1; dsimp [u,w]; ring

private theorem multipleC {n k} (hn : 0 < n) (hk : 0 < k) :
    F.C (k*n) ⊆ F.C (2*n) := by
  have allP (w) (hw : w ∈ F.P (k*n)) : w ∈ F.C (2*n) := by
    let u := F.anchor n
    let z := (u+w)/2
    have h := F.cover hn hk (F.anchor_mem n) hw ((F.L n).zero_mem)
    have hz : z ∈ F.P n ∨ z ∈ F.P (2*n) := by simpa [z,u] using h
    have t : z ∈ F.C (2*n) := hz.elim (fun hh => F.growC hn (F.inside hh)) F.inside
    have v := F.diffC t (F.growC hn (F.inside (F.anchor_mem n)))
    have s := F.shiftC t v
    convert s using 1; dsimp [z,u]; ring
  have incl : F.L (k*n) ≤ F.L (2*n) :=
    F.minimal (fun x hx y hy => F.diffC (allP x hx) (allP y hy))
  intro x hx
  have t := F.shiftC (allP _ (F.anchor_mem _)) (incl hx)
  simpa using t

include F in
/-- No family of fibers can satisfy the local cover, convexity and sum constraints. -/
theorem impossible : False := by
  let h := F.anchor 120
  have mem (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (e : k*n = 120) : h ∈ F.C (2*n) := by
    apply F.multipleC hn hk
    rw [e]
    exact F.inside (F.anchor_mem 120)
  have split (n : ℕ) (hn : 0 < n) (hc : h ∈ F.C n) := F.coverC hn hc
  have s1 := split 2 (by decide) (mem 1 120 (by decide) (by decide) rfl)
  have s2 := split 4 (by decide) (mem 2 60 (by decide) (by decide) rfl)
  have s3 := split 6 (by decide) (mem 3 40 (by decide) (by decide) rfl)
  have s4 := split 8 (by decide) (mem 4 30 (by decide) (by decide) rfl)
  have s5 := split 10 (by decide) (mem 5 24 (by decide) (by decide) rfl)
  rcases s1 with a|a
  · have b := s2.resolve_left (F.schur (by decide) (by decide) a a)
    have c := s3.resolve_left (fun c => F.schur (by decide) (by decide) a c b)
    rcases s5 with d|d
    · exact F.schur (by decide) (by decide) a b d
    · exact F.schur (by decide) (by decide) b c d
  · have b := s4.resolve_left (F.schur (by decide) (by decide) a a)
    have c := s3.resolve_right (fun c => F.schur (by decide) (by decide) a c b)
    rcases s5 with d|d
    · exact F.schur (by decide) (by decide) a c d
    · exact F.schur (by decide) (by decide) a b d

end Fibers
#print axioms Fibers.impossible
end Erdos949Core
