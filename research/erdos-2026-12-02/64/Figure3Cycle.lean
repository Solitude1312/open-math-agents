import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fin.VecNotation

namespace Erdos64Figure3

-- Pirzada, Shah and Baskoro, Fig. 3 (2022). Labels 0 through 7 denote,
-- in order, the apex, center, outer left/right, inner left/right,
-- and lower left/right vertices.
def edges : List (Nat × Nat) :=
  [(0,1), (0,6), (0,7), (1,2), (1,3), (2,3), (2,4), (4,7),
   (3,5), (5,6), (6,7)]

def order : Fin 8 → Nat := ![2, 4, 7, 0, 6, 5, 3, 1]

-- Addition on Fin 8 wraps the last edge back to the first vertex.
theorem eight_cycle :
    (List.ofFn order).Nodup ∧
      (∀ i : Fin 8, order i < 8) ∧
      ∀ i : Fin 8, (min (order i) (order (i+1)),
                      max (order i) (order (i+1))) ∈ edges := by
  decide +kernel

end Erdos64Figure3
