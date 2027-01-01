/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.PaleyParameters
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.CyclicSymmetry
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The five finite graph instances in the two figures

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Paley

/-- The six-vertex complete graph at the left of Figure 1.
There is no nonadjacent pair, so the last parameter may be zero. -/
theorem six : (⊤ : SimpleGraph (Fin 6)).IsSRGWith 6 5 4 0 := by
  simpa using (SimpleGraph.IsSRGWith.top (V := Fin 6) (μ := 0))

/-- The field size used in the nine-vertex Paley example. -/
theorem nine_size [Fintype (GaloisField 3 2)] :
    Fintype.card (GaloisField 3 2) = 4*2+1 := by
  rw [← Nat.card_eq_fintype_card,GaloisField.card 3 2 (by decide)]
  decide

/-- The parameters of the middle graph of Figure 1. -/
theorem nine [Fintype (GaloisField 3 2)] [DecidableEq (GaloisField 3 2)] :
    (graph nine_size).IsSRGWith 9 4 1 2 :=
  parameters nine_size

/-- The prime field size in the left plot of Figure 2. -/
theorem size101 : Fintype.card (ZMod 101) = 4*25+1 :=
  ZMod.card 101

/-- The parameters of the field graph underlying the first plotted example. -/
theorem left [Fact (Nat.Prime 101)] :
    (graph size101).IsSRGWith 101 50 24 25 :=
  parameters size101

/-- A three-by-three Latin square realizes the last graph in Figure 1. -/
theorem latin_nine :
    (Latin.graph (Latin.board (Latin.cyclic 1))).IsSRGWith 9 6 3 6 :=
  Latin.cyclic_srg 1

/-- The cyclic Latin graph of order 50 realizes the second plot.
Its automorphism group is nontrivial. -/
theorem right :
    (Latin.graph (Latin.board (Latin.cyclic 48))).IsSRGWith 2500 147 50 6 ∧
    ¬ Latin.Rigid (Latin.board (Latin.cyclic 48)) :=
  ⟨Latin.cyclic_srg 48,Latin.cyclic_not_rigid 48⟩

end Paley

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
