/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.RetainedRoots
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Signed crossing energies and nonzero directions for A.1 and A.2

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {m k p : ℕ} {a b d t x g w γ u v : ℝ}


namespace Leading

open Qatlib.Papers.WongMultimark16

/-- The physical energy of both retained blocks at their crossing. -/
theorem energy (hx : 0 < x) (ha : 0 ≤ a) :
    -firstStageRate x a * backgroundEigenvalue x a = -(a+1) := by
  unfold firstStageRate
  field_simp
  linarith [background_eigenvalue_equation x a hx ha]

/-- The crossing has positive jumping rate. -/
theorem crossing_pos (hx : 0 < x) (ha : 0 ≤ a) : 0 < firstStageRate x a :=
  div_pos (sub_pos.mpr (size_lt_background_eigenvalue x a hx ha)) hx

/-- The marked two-color block, with the common factor put back.
The second coordinate is nonzero for any positive weight. -/
theorem marked_mode (hx : 0 < x) (ha : 0 < a) :
    let γ := firstStageRate x a
    Mode ((-γ) • markedBlock x a γ) ![γ * Real.sqrt (a*x),a] (-(a+1)) := by
  have hg := crossing_pos hx ha.le
  have he := (div_eq_iff hx.ne').mp (show
      (a+1)/x = (firstStageRate x a)^2 + firstStageRate x a from
      (sub_eq_iff_eq_add.mp (first_stage_rate_error x a hx ha.le)))
  dsimp only
  refine ⟨fun h => ha.ne' (congrFun h 1 : a = 0),?_⟩
  rw [Matrix.smul_mulVec]
  funext i
  fin_cases i <;> simp [markedBlock]
  · field_simp
    ring
  · have hr := Real.sq_sqrt (show 0 ≤ a*x by positivity)
    linear_combination - (firstStageRate x a)^2 * hr + a * he

/-- The background vector of the same-clique configuration. -/
theorem same_mode (hx : 0 < x) (ha : 0 ≤ a) :
    Mode ((-firstStageRate x a) • sameCliqueBackgroundBlock x a)
      ![Real.sqrt x,Real.sqrt (a*x),backgroundEigenvalue x a] (-(a+1)) := by
  have ht := hx.trans (size_lt_background_eigenvalue x a hx ha)
  refine ⟨fun h => ht.ne' (congrFun h 2 : backgroundEigenvalue x a = 0),?_⟩
  rw [Matrix.smul_mulVec,same_clique_background_eigenvector x a hx ha,
    smul_smul,energy hx ha]

/-- The four-color reciprocal configuration uses weight one. -/
theorem bridge_mode (hx : 0 < x) :
    Mode ((-firstStageRate x 1) • bridgeBackgroundBlock x)
      ![Real.sqrt (2*x),backgroundEigenvalue x 1] (-2) := by
  have ht := hx.trans (size_lt_background_eigenvalue x 1 hx (by norm_num))
  refine ⟨fun h => ht.ne' (congrFun h 1 : backgroundEigenvalue x 1 = 0),?_⟩
  rw [Matrix.smul_mulVec,bridge_background_eigenvector x hx,smul_smul,
    energy hx (by norm_num)]
  norm_num

end Leading

end Qatlib.Papers.WongMultimark16.Search.Physical
