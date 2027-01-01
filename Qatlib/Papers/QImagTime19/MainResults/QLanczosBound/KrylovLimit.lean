/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.KrylovSpace
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Convergent power combinations in the small-step limit

For any fixed Krylov degree in arXiv:1901.07653v3, p. 5, every
classical trial state is the limit of actual QLanczos trial states.
The approaching vectors are formed from finite differences, avoiding
the collapse of the raw columns at zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.KrylovLimit

open Matrix
open scoped Matrix.Norms.L2Operator
open Pencil Trajectory EvenTable
open FilterScale (filterOp)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ} {ψ : State ι} {m : ℕ}
open Filter Topology KrylovSpace

/-- The divided difference converges in matrix norm as τ tends to zero
from either side. -/
theorem difference_tendsto (H : Matrix ι ι ℂ) :
    Tendsto (difference H) (𝓝[≠] (0:ℝ)) (𝓝 H) := by
  have hs : Tendsto (fun t : ℝ => t⁻¹ • (NormedSpace.exp (t • H) - 1))
      (𝓝[≠] 0) (𝓝 H) := by
    simpa only [zero_add,zero_smul,NormedSpace.exp_zero,Matrix.one_mul] using
      (hasDerivAt_exp_smul_const H (0:ℝ)).tendsto_slope_zero
  have ht : Tendsto (fun t : ℝ => -(2*t)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (((tendsto_const_nhds (x := (2:ℝ))).mul
        (show Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)).neg)
    · filter_upwards [self_mem_nhdsWithin] with t (h : t ≠ 0)
      exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero h)
  refine (hs.comp ht).congr' (Eventually.of_forall fun t => ?_)
  rw [Function.comp_apply,difference,filterOp,inv_neg,neg_smul,← smul_neg,neg_sub]

/-- Evaluation of a matrix on a fixed starting state is continuous. -/
theorem continuous_action (ψ : State ι) :
    Continuous (fun A : Matrix ι ι ℂ => hamCLM A ψ) := by
  have h : Continuous (fun A : Matrix ι ι ℂ => hamCLM A) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  exact h.clm_apply continuous_const

/-- Every fixed divided-difference power converges to the corresponding
Hamiltonian power on the initial vector. -/
theorem power_tendsto (H : Matrix ι ι ℂ) (ψ : State ι) (j : ℕ) :
    Tendsto (fun τ => power (difference H τ) ψ j) (𝓝[≠] (0:ℝ)) (𝓝 (power H ψ j)) :=
  ((continuous_action ψ).tendsto _).comp ((difference_tendsto H).pow j)

/-- The complete finite family converges, before taking any span. -/
theorem family_tendsto (H : Matrix ι ι ℂ) (ψ : State ι) (m : ℕ) :
    Tendsto (fun τ => powers (difference H τ) ψ m) (𝓝[≠] (0:ℝ)) (𝓝 (powers H ψ m)) :=
  tendsto_pi_nhds.mpr fun i => power_tendsto H ψ i.val

/-- Each vector in the classical space is approached by a family of actual
normalized-column trial vectors. No independence is assumed. -/
theorem approximate (hψ : ψ ≠ 0) {x : State ι} (hx : x ∈ space H ψ m) :
    ∃ f : ℝ → State ι, Tendsto f (𝓝[≠] 0) (𝓝 x) ∧
      ∀ τ, τ ≠ 0 → f τ ∈ trialSpace (columns H τ ψ m) := by
  obtain ⟨c,rfl⟩ := trial_iff.mp hx
  refine ⟨fun τ => synthesize (powers (difference H τ) ψ m) c,?_,?_⟩
  · unfold synthesize
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.smul (power_tendsto H ψ i.val)
  · intro τ hτ
    rw [qlanczos_eq H hτ hψ]
    exact synthesize_mem _ _

end Qatlib.Papers.QImagTime19.MainResults.QLanczosBound.KrylovLimit
