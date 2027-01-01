/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.RationalEnvelope
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A rational bound for the left plot of Figure 2

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Envelope

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t a b c D : ℝ}

/-- A uniform upper bound on the Paley search in Figure 2
at its specified rate. Only the four graph parameters are needed. -/
theorem left_cap (h : G.IsSRGWith 101 50 24 25) (w : V) (t : ℝ) :
    success G w (1/50) t < 991936837195/1000000000000 := by
  apply certificate h (by decide) w t 982501 1350377 675901
    (999994524870089486401) ![3156318161258651,21923234063551,-21374321862151]
    ![309450,16077151/50,308025]
  · norm_num
  · funext i
    fin_cases i <;> norm_num [apply3,step]
  · funext i
    fin_cases i <;> norm_num [apply3,step,vecHead,vecTail]
  · norm_num [mass]

end Envelope

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
