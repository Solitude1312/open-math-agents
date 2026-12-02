import Mathlib

/-! An integer-coordinate certificate for testing the strategy of choosing a
diameter endpoint in Erdős 982. The original problem allows any vertex. -/

namespace Diameter982

def p : Fin 10 → ℤ × ℤ :=
  ![(0, 0), (98, 355), (102, 365), (132, 382), (158, 372),
    (1000, 0), (158, -372), (132, -382), (102, -365), (98, -355)]

def signedArea (i j k : Fin 10) : ℤ :=
  ((p j).1 - (p i).1) * ((p k).2 - (p i).2) -
  ((p j).2 - (p i).2) * ((p k).1 - (p i).1)

def squared (i j : Fin 10) : ℤ :=
  ((p j).1 - (p i).1)^2 + ((p j).2 - (p i).2)^2

def count (i : Fin 10) : ℕ :=
  ((Finset.univ.erase i).image (squared i)).card

set_option maxRecDepth 100000 in
theorem certificate :
    (∀ i j k : Fin 10, i < j → j < k → signedArea i j k < 0) ∧
    squared 0 5 = 1000000 ∧
    (∀ i j : Fin 10, i < j → (i, j) ≠ (0, 5) → squared i j < 1000000) ∧
    count 0 = 4 ∧ count 5 = 4 ∧ 5 ≤ count 1 := by
  decide +kernel

#print axioms certificate

end Diameter982
