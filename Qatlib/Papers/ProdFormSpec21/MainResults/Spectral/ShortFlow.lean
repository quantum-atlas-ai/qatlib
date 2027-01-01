/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.BoundedPath
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuous Schrödinger propagators for the short-time comparison
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Set Filter
open scoped Topology
variable {K K₁ K₂ P₁ R₁ A₁ U₁ : ℝ → Matrix (Fin D) (Fin D) ℂ} {η : ℝ → ℝ}


/-- Existence of genuine Schrödinger propagation at every short
duration used here. The proof solves the equation on a longer
interval, giving ordinary two-sided derivatives also at 0 and 1. -/
theorem ControlledPath.propagator (h : ControlledPath K) (ht : 0 ≤ t) (h' : t ≤ 1/256) :
    ∃ U, Propagates K U t := by
  let f := fun s (X : Matrix (Fin D) (Fin D) ℂ) => speed t • (extendedPath K s * X)
  let t₀ : Icc (-1:ℝ) 2 := ⟨0,by norm_num⟩
  have hpic : IsPicardLindelof f t₀ 1 1 0 (1/2) 1 := by
    constructor
    · intro s _
      apply LipschitzOnWith.of_dist_le_mul
      intro X _ Y _
      rw [dist_eq_norm,dist_eq_norm]
      dsimp only [f]
      rw [← smul_sub,← mul_sub]
      exact (h.speed_bound ht h' s _).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
    · intro X _
      exact ((show Continuous (fun _ : ℝ => speed t) from continuous_const).smul
        (h.extension.1.mul (show Continuous (fun _ : ℝ => X) from continuous_const))).continuousOn
    · intro s _ X hX
      have ho : ‖(1 : Matrix (Fin D) (Fin D) ℂ)‖ ≤ 1 :=
        l2_norm_unitary_le_one (unitaryGroup (Fin D) ℂ).one_mem
      refine (h.speed_bound ht h' s _).trans ?_
      have hb := norm_le_of_mem_closedBall hX
      norm_num at hb ⊢
      linarith only [ho,hb]
    · norm_num [t₀]
  obtain ⟨U,hU,hv⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨U,hU,fun s hs => ?_⟩
  have hI : s ∈ Ioo (-1:ℝ) 2 := ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  have hu := (hv s (Ioo_subset_Icc_self hI)).hasDerivAt (Icc_mem_nhds hI.1 hI.2)
  simpa only [f,h.extension.2.2 s hs] using hu

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
