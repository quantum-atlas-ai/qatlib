/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Distance

@[expose] public section

/-!
# Multiple steps in full diamond norm

An Euler map can increase the trace norm. The telescoping estimate keeps
its geometric growth factor instead of iterating a channel contraction.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Euler

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open MeasureTheory

variable {D m r : ℕ}

theorem tensor_step (M : Module.End ℂ (Operator D)) (n : ℕ) (X : Joint D r) :
    tensorLeft (M^(n+1)) X = tensorLeft M (tensorLeft (M^n) X) := by
  rw [pow_succ']
  exact tensorLeft_comp M (M^n) X

namespace Spec

variable (S : Spec D m)

theorem flow_power {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    S.flow t ht ^ n = S.flow (n*t) (by positivity) := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro X
    change X = lindbladSemigroup S.model ((0 : ℕ) * t) X
    rw [Nat.cast_zero,zero_mul,lindbladSemigroup_zero_apply]
  | succ n ih =>
    rw [pow_succ',ih]
    apply LinearMap.ext
    intro X
    change lindbladSemigroup S.model t (lindbladSemigroup S.model (n*t) X) =
      lindbladSemigroup S.model ((↑(n+1) : ℝ)*t) X
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (_*t),lindbladSemigroup_add]

/-- A finite version of Eq. (77) on arbitrary reference matrices. -/
theorem power_error {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (X : Joint D r) :
    (tensorLeft (S.step t ^ n) X - tensorLeft (S.flow t ht ^ n) X).traceNorm ≤
      2*((1+(t*S.size)^2)^n-1)*X.traceNorm := by
  induction n with
  | zero => simp [Matrix.traceNorm_zero]
  | succ n ih =>
    let Y := tensorLeft (S.step t ^ n) X
    let Z := tensorLeft (S.flow t ht ^ n) X
    have hz : Z.traceNorm ≤ X.traceNorm := by
      unfold Z
      rw [S.flow_power ht]
      exact S.flow_contraction _ _
    have ha : (tensorLeft (S.step t) (Y-Z)).traceNorm ≤
        (1+(t*S.size)^2)*(2*((1+(t*S.size)^2)^n-1)*X.traceNorm) :=
      (S.step_bound ht _).trans (mul_le_mul_of_nonneg_left ih (by positivity))
    have hb := (S.step_error ht Z).trans (mul_le_mul_of_nonneg_left hz (by positivity))
    rw [tensor_step,tensor_step]
    have he : tensorLeft (S.step t) Y - tensorLeft (S.flow t ht) Z =
        tensorLeft (S.step t) (Y-Z) +
        (tensorLeft (S.step t) Z - tensorLeft (S.flow t ht) Z) := by
      rw [tensorLeft_sub]
      abel
    rw [he]
    exact ((Matrix.traceNorm_add_le _ _).trans (add_le_add ha hb)).trans_eq (by
      rw [pow_succ]
      ring)

/-- Repeated approximate evolution versus the exact channel at total
time nt. The estimate also applies when n or t is zero. -/
theorem power_diamond {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    finiteDiamondNorm (S.step t ^ n - S.flow (n*t) (by positivity)) ≤
      ENNReal.ofReal (2*((1+(t*S.size)^2)^n-1)) := by
  have hp := one_le_pow₀ (show (1:ℝ) ≤ 1+(t*S.size)^2 from
    le_add_of_nonneg_right (sq_nonneg _)) (n := n)
  rw [← S.flow_power ht n]
  refine (finiteDiamondNorm_le_iff_uniform _ _ _ _ (mul_nonneg zero_le_two
    (sub_nonneg.mpr hp))).mpr ?_
  intro r X
  rw [diamond_tensorLeft_map_sub]
  exact S.power_error ht n X

end Spec

end Qatlib.Papers.LindbladSim16.MainResults.Euler
