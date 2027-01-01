/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Scaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A parameter family testing the last scalar implication

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open ScalarModels
variable {n k l m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The sequence N=t³+1, k=t², λ=t²−t, μ=1 satisfies (2)
and the scalar growth bound k³ ≤ (μN)². -/
theorem numerical_params (t : ℕ) (ht : 2 ≤ t) :
    (t^2)*(t^2-(t^2-t)-1) = (t^3+1-t^2-1)*1 ∧
    (t^2)^3 ≤ (1*(t^3+1))^2 := by
  have he : t ≤ t^2 := by nlinarith
  have hf : t^2 ≤ t^3 := by nlinarith [Nat.mul_le_mul_left (t^2) (show 1 ≤ t by omega)]
  rw [show t^2-(t^2-t) = t by omega,mul_one,one_mul]
  constructor
  · rw [Nat.mul_sub,show t^2*t = t^3 by ring]
    omega
  · rw [show (t^2)^3 = (t^3)^2 by ring]
    gcongr
    omega

/-- The numerical family does not consist of actual graphs. -/
theorem no_realization (t : ℕ) (ht : 2 ≤ t) :
    ¬ G.IsSRGWith (t^3+1) (t^2) (t^2-t) 1 := by
  intro h
  have he : t ≤ t^2 := by nlinarith
  have hf : t^2+1 < t^3+1 := by
    nlinarith [Nat.mul_le_mul_left (t^2) ht]
  have hu := local_bound h hf (by decide)
  have hv : 2*t ≤ t^2 := by nlinarith
  omega

/-- At these scalars the relative normalization squared has this
closed expression, with limiting value one half. -/
theorem numerical_overlap (t : ℕ) (ht : 2 ≤ t) :
    (overlap (t^3+1) (t^2) (t^2-t) 1)^2 =
      (1+1/(t:ℝ)^3)^2 / (1+(1+1/(t:ℝ))^2) := by
  have he : t ≤ t^2 := by nlinarith
  have hp : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  rw [overlap_eq (by positivity) (by positivity) (by decide),div_pow,
    Real.sq_sqrt (by unfold small; positivity),one_pow,small,factor,separation]
  rw [Nat.cast_sub he]
  push_cast
  field_simp
  ring

/-- Sparsity alone would not distinguish this family. -/
theorem numerical_sparse : Filter.Tendsto (fun t : ℕ => (t:ℝ)^2/((t:ℝ)^3+1))
    Filter.atTop (nhds 0) := by
  have hz : Filter.Tendsto (fun t : ℕ => 1/(t:ℝ)) Filter.atTop (nhds 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) _ hz
  filter_upwards [Filter.eventually_gt_atTop 0] with t ht
  field_simp
  linarith

/-- With the printed order comparison alone, even relative convergence
of the squared overlap to one can fail. -/
theorem numerical_limit : Filter.Tendsto
    (fun t : ℕ => (overlap (t^3+1) (t^2) (t^2-t) 1)^2) Filter.atTop (nhds (1/2)) := by
  have ht : Filter.Tendsto (fun t : ℕ => 1/(t:ℝ)) Filter.atTop (nhds 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have h : Filter.Tendsto (fun t : ℕ => (1+1/(t:ℝ)^3)^2/(1+(1+1/(t:ℝ))^2))
      Filter.atTop (nhds (1/2)) := by
    have e := (((ht.pow 3).const_add 1).pow 2).div
      (((ht.const_add 1).pow 2).const_add 1) (by norm_num)
    norm_num [div_pow] at e ⊢
    exact e
  exact h.congr' ((Filter.eventually_ge_atTop 2).mono fun t ht' =>
    (numerical_overlap t ht').symm)

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
