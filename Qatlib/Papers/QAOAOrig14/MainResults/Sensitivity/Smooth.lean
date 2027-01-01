/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Sensitivity.Evolution
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-!
# Real differentiability of the alternating circuit and the objective

Differentiate over a general real space, so the same result covers
both the full parameter box and its coordinate lines.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {p : ℕ}

open scoped Matrix.Norms.L2Operator

namespace Sensitivity


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance : NormedAlgebra ℝ (Matrix (V → Bool) (V → Bool) ℂ) :=
  NormedAlgebra.restrictScalars ℝ ℂ _

private theorem evolve_diff (A : Matrix (V → Bool) (V → Bool) ℂ)
    {f : E → ℝ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun x => evolve (f x) A) :=
  Differentiable.comp (𝕜 := ℝ) (f := f) (g := fun r => evolve r A)
    (fun r => (evolve_derivative r).differentiableAt) hf

/-- The same matrix that the physical program executes is differentiable
in all angle coordinates jointly. -/
theorem circuit_diff (c : (V → Bool) → ℝ) {β γ : E → Fin p → ℝ}
    (hb : Differentiable ℝ β) (hg : Differentiable ℝ γ) :
    Differentiable ℝ (fun x => circuit p (β x) (γ x) c) := by
  induction p with
  | zero => simp only [circuit]; exact differentiable_const _
  | succ p ih =>
    have h₁ : Differentiable ℝ (fun x (i : Fin p) => β x i.succ) :=
      differentiable_pi.mpr (fun i => differentiable_pi.mp hb i.succ)
    have h₂ : Differentiable ℝ (fun x (i : Fin p) => γ x i.succ) :=
      differentiable_pi.mpr (fun i => differentiable_pi.mp hg i.succ)
    simp only [circuit,step]
    exact (ih h₁ h₂).mul ((evolve_diff _ (differentiable_pi.mp hb 0)).mul
      (evolve_diff _ (differentiable_pi.mp hg 0)))

private def readPlus : Matrix (V → Bool) (V → Bool) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => star (plus V) ⬝ᵥ (A *ᵥ plus V)
      map_add' := by intros; rw [Matrix.add_mulVec,dotProduct_add]
      map_smul' := by intros; rw [Matrix.smul_mulVec,dotProduct_smul]; rfl }

/-- Real differentiability of Eq. (7) along every differentiable family
of angles, including at boundary points of the optimization box. -/
theorem mean_diff (C : Clauses V I) {β γ : E → Fin p → ℝ}
    (hb : Differentiable ℝ β) (hg : Differentiable ℝ γ) :
    Differentiable ℝ (fun x => C.mean (β x) (γ x)) := by
  have hc := circuit_diff C.cost hb hg
  have hd := (hc.star.mul (differentiable_const (driver C.cost))).mul hc
  have hf := (Complex.reCLM.differentiable.comp ((readPlus (V := V)).differentiable.comp hd))
  have he : (fun x => C.mean (β x) (γ x)) =
      (Complex.reCLM ∘ readPlus ∘ (fun x => star (circuit p (β x) (γ x) C.cost) *
        driver C.cost * circuit p (β x) (γ x) C.cost)) := by
    funext x
    exact congrArg Complex.re (C.mean_eq (β x) (γ x))
  rw [he]
  exact hf

end Sensitivity

end Qatlib.Papers.QAOAOrig14.MainResults
