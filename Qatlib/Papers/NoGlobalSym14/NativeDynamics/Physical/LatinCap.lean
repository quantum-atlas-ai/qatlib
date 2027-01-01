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
# A rational bound for the right plot of Figure 2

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

/-- A uniform upper bound on the Latin square search in Figure 2
at its specified rate. Only the four graph parameters are needed. -/
theorem right_cap (h : G.IsSRGWith 2500 147 50 6) (w : V) (t : ℝ) :
    success G w (103/14994) t < 987206744115/1000000000000 := by
  apply certificate h (by decide) w t 1508611 2626490 1259284
    (15361686696148419660537609222885613/2601) ![41437806636090113958708064,325855609202373944388403,-9374171456439460380624]
    ![116763835/2601,19005006677/127449,365357215/2601]
  · norm_num
  · funext i
    fin_cases i <;> norm_num [apply3,step]
  · funext i
    fin_cases i <;> norm_num [apply3,step,vecHead,vecTail]
  · norm_num [mass]

end Envelope

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
