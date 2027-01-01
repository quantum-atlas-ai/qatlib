/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PathControl
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Smooth local inversion at the identity for noncommuting matrix generators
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
open scoped ContDiff

/-- The matrix exponential has a twice-continuously differentiable
local inverse near the origin of generator space. Neither simultaneous
diagonalization nor a global smooth branch is required. -/
theorem exp_neighborhood (D : ℕ) :
    ∃ (r : ℝ) (L : Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ),
      0 < r ∧ ∀ X, ‖X‖ < r → L (NormedSpace.exp X) = X ∧
        ContDiffAt ℝ 2 L (NormedSpace.exp X) := by
  let A := Matrix (Fin D) (Fin D) ℂ
  let E : A ≃L[ℝ] A := ContinuousLinearEquiv.refl ℝ A
  have hd : HasFDerivAt NormedSpace.exp (E : A →L[ℝ] A) 0 := hasFDerivAt_exp_zero
  have h : ContDiffAt ℝ 2 NormedSpace.exp (0:A) :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (0:A)).contDiffAt
  have h₂ : (2:WithTop ℕ∞) ≠ 0 := by norm_num
  let L := h.localInverse hd h₂
  have hi : ∀ᶠ X : A in 𝓝 0, L (NormedSpace.exp X) = X :=
    (h.hasStrictFDerivAt' hd h₂).eventually_left_inverse
  have hs : ContDiffAt ℝ 2 L (NormedSpace.exp (0:A)) := h.to_localInverse hd h₂
  have hh : ∀ᶠ X : A in 𝓝 0, ContDiffAt ℝ 2 L (NormedSpace.exp X) :=
    h.continuousAt.eventually (hs.eventually (by decide))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (hi.and hh)
  exact ⟨r,L,hr,fun X hx => hball (by simpa using hx)⟩

/-- Each fixed-generator evolution is a smooth curve of matrices. -/
theorem evolution_c2 (F : Matrix (Fin D) (Fin D) ℂ) (s : ℝ) :
    ContDiffAt ℝ 2 (HamiltonianEvolution F) s := by
  rw [generator_path]
  have h : ContDiffAt ℝ 2 (fun t : ℝ => t • rotate F) s :=
    contDiffAt_id.smul contDiffAt_const
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt.comp s h

/-- The unsimplified physical split step is smooth even where the
principal energy spectrum itself would need a separate branch check. -/
theorem pulse_c2 (F G : Matrix (Fin D) (Fin D) ℂ) (δ s : ℝ) :
    ContDiffAt ℝ 2 (fun u => pulse F G δ (δ*u)) s := by
  have h : ContDiffAt ℝ 2 (fun u => δ*u) s := contDiffAt_const.mul contDiffAt_id
  have h' : ContDiffAt ℝ 2 (fun u => δ-δ*u) s := contDiffAt_const.sub h
  exact ((evolution_c2 F _).comp s h').mul ((evolution_c2 G _).comp s h)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
