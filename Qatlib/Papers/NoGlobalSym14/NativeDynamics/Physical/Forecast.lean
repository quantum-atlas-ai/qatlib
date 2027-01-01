/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Law
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Constants
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Calibration of the two-level formula against the full walk

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open ScalarModels
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : (i : ℕ) → SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj]
variable {N K L M : ℕ → ℕ} {T γ p : ℕ → ℝ}

/-- The source's analytic prediction with *its* finite constants
and the proposed jumping rate, without setting their limits by hand. -/
def prediction (n k l m : ℕ) (t : ℝ) : ℝ :=
  let γ := gammaC2 k n m
  let C := coefficient k l m
  ‖twoLevelAmplitude (overlap n k l m) (case2Eplus γ C n k m)
    (case2Eminus γ C n k m) t‖^2

/-- The time-dependent probability of the paper's effective system
at a fixed multiple of the physical square-root scale. -/
theorem analytic (h : family G N K L M) (s : ℝ) :
    Tendsto (fun i => prediction (N i) (K i) (L i) (M i) (s*Real.sqrt (N i)))
      atTop (𝓝 ((Real.sin s)^2)) := by
  have hs := (Real.continuous_sin.tendsto _).comp ((frequency_limit h).mul_const s)
  have hl := ((overlap_limit h).pow 2).mul (hs.pow 2)
  rw [one_pow,one_mul,one_mul] at hl
  refine hl.congr (fun i => ?_)
  simp only [Function.comp_apply,prediction,case2_successProbability]
  rw [mul_assoc,mul_comm (Real.sqrt (N i)) s]

/-- The *physical* output at the same time has the same limit,
using the exact Schrödinger evolution. -/
theorem physical (h : family G N K L M) (w : (i : ℕ) → V i)
    {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun i => success (G i) (w i) (gammaC2 (K i) (N i) (M i))
      (s*Real.sqrt (N i))) atTop (𝓝 ((Real.sin s)^2)) := by
  have ht : ∀ᶠ i in atTop, s*Real.sqrt (N i) ∈ Icc 0 (s*Real.sqrt (N i)) :=
    Eventually.of_forall fun i => ⟨by positivity,le_rfl⟩
  have he := (second_curve (T := fun i => s*Real.sqrt (N i)) h w ht).add_const ((Real.sin s)^2)
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [h.1.eventually (eventually_gt_atTop 0)] with i hi
  rw [mul_div_cancel_right₀ _ (by positivity),sub_add_cancel]

/-- An error estimate in limit form compares the actual walk with the
effective formula as stated, without assuming exact two-state dynamics. -/
theorem agreement (h : family G N K L M) (w : (i : ℕ) → V i)
    {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun i => success (G i) (w i) (gammaC2 (K i) (N i) (M i))
      (s*Real.sqrt (N i)) - prediction (N i) (K i) (L i) (M i) (s*Real.sqrt (N i)))
      atTop (𝓝 0) := by
  simpa using (physical h w hs).sub (analytic h s)

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
