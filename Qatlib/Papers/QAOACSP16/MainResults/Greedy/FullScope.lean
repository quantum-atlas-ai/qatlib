/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full-scope Boolean guarantee averaged over the input instances

The output is the actual simultaneous greedy assignment using
the two active-score comparisons. The claim here concerns its
average satisfied fraction. It does not require or assert that
the sign centered at the mean is unbiased.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Greedy

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality Dependence
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable {F : CSPFamily V P} {k D : ℕ}

/-- Translate the expected centered count into the actual
satisfaction fraction and the family random-assignment baseline. -/
theorem fraction_identity (F : CSPFamily V P) :
    F.instanceLaw.expect (fun ω => uniformCube.expect fun r =>
      uniformCube.expect fun x => satFraction (F.instance ω) (output F r x ω)) =
      F.muFamily + (1/(F.m:ℝ)) * F.instanceLaw.expect (fun ω =>
        uniformCube.expect fun r => uniformCube.expect fun x => score F r x ω) := by
  have he (ω r x) :
      satFraction (F.instance ω) (output F r x ω) =
        mu (F.instance ω) + 1/(F.m:ℝ) * score F r x ω := by
    have hp : 0 < (F.m:ℝ) := Nat.cast_pos.mpr F.hm
    change satValue (F.instance ω) (output F r x ω) / F.m = _
    rw [score]
    field_simp
    ring
  simp_rw [he]
  simp only [Avg.add,Avg.constant,Avg.mul]
  rw [CSPFamily.muFamily_eq_expect]
  rfl

/-- The scale in Section 6 for the corrected algorithm. Boolean
tables with a nonzero full-scope coefficient satisfy the needed
derivative hypothesis at every variable on the scope. -/
theorem full_scope (ht : F.Typical) (hw : F.BoundedArity k)
    (hb : ∀ i p z, (F.pred i p).val z = 0 ∨ (F.pred i p).val z = 1)
    (hn : ∀ i, (F.scope i).Nonempty) (hd : F.BoundedDegree D) (hD : 0 < D)
    (htop : ∀ i p, Walsh.coeff (F.pred i p).val (F.scope i) ≠ 0) :
    F.muFamily + 1/(64*8^k*Real.sqrt D) ≤
      F.instanceLaw.expect (fun ω => uniformCube.expect fun r =>
        uniformCube.expect fun x => satFraction (F.instance ω) (output F r x ω)) := by
  have he (i p j) (hj : j ∈ F.scope i) : essential (F.pred i p) j :=
    of_top _ _ (by rw [F.pred_scope];exact hj) (by rw [F.pred_scope];exact htop i p)
  have hp : 0 < (F.m:ℝ) := Nat.cast_pos.mpr F.hm
  rw [fraction_identity]
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (average ht hw hb he hn hd hD) (by positivity : (0:ℝ) ≤ 1/F.m)))
  field_simp

end Qatlib.Papers.QAOACSP16.MainResults.Greedy
