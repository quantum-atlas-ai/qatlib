/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.FigureGraphs
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.ThreeCurves
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.PaleyCap
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinCap
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Complete
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite plots and their distinction from perfect search

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Figures

open Cells

/-- The complete graph pictured in Figure 1 transfers exactly. -/
theorem complete (w : Fin 6) :
    success ⊤ w (1/(6:ℝ)) (stop 6) = 1 := by
  simpa using Boundary.complete Paley.six (by decide) w

/-- The two graphs of order nine have different cell multiplicities. -/
theorem nine [Fintype (GaloisField 3 2)] [DecidableEq (GaloisField 3 2)]
    (x : GaloisField 3 2) (y : Latin.Cell (Latin.board (Latin.cyclic 1))) (γ t : ℝ) :
    measuredMass (Paley.graph Paley.nine_size) x γ t = curves 9 4 1 2 γ t ∧
    measuredMass (Latin.graph (Latin.board (Latin.cyclic 1))) y γ t = curves 9 6 3 6 γ t :=
  ⟨measure Paley.nine x γ t,measure Paley.latin_nine y γ t⟩

/-- First plot at the dense rate 1/50. -/
theorem left [Fact (Nat.Prime 101)] (w : ZMod 101) (t : ℝ) :
    measuredMass (Paley.graph Paley.size101) w (1/50) t = curves 101 50 24 25 (1/50) t ∧
    success (Paley.graph Paley.size101) w (1/50) t < 991936837195/1000000000000 :=
  ⟨measure Paley.left w _ t, Envelope.left_cap Paley.left w t⟩

/-- Second plot at equation (7), in any realization with these parameters. -/
theorem right_rate :
    ScalarModels.gammaC2 147 2500 6 = 103/14994 := by
  norm_num [ScalarModels.gammaC2]

/-- The cyclic example is one possible realization without a claim
that the plotted Latin square is specified up to isomorphism. -/
theorem right (w : Latin.Cell (Latin.board (Latin.cyclic 48))) (t : ℝ) :
    let G := Latin.graph (Latin.board (Latin.cyclic 48))
    let γ := ScalarModels.gammaC2 147 2500 6
    measuredMass G w γ t = curves 2500 147 50 6 γ t ∧
    success G w γ t < 987206744115/1000000000000 := by
  dsimp only
  rw [right_rate]
  exact ⟨measure Paley.right.1 w _ t,Envelope.right_cap Paley.right.1 w t⟩

end Figures

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
