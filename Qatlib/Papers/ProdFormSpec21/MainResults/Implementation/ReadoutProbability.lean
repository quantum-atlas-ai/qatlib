/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.ReadoutLinear
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.ReadoutBalanced
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A quadratic probability guarantee for both measurements of Appendix G

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace Readout

open PhaseCircuit
variable {U V P Q : Matrix (Fin D) (Fin D) ℂ}
variable {p q a b : ℂ} {w : EuclideanSpace ℂ (Fin D)}
variable {f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {r : Fin D → ℝ} {z : ℝ} {xs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {α β γ η ξ : ℂ}
variable {v₀ v₁ w₀ w₁ r₀ r₁ : EuclideanSpace ℂ (Fin D)}
variable {j k₀ k₁ : Fin D}


/-- The balanced output is an ideal two-component superposition plus a residual. -/
theorem separate (U : Matrix (Fin D) (Fin D) ℂ) (v w : EuclideanSpace ℂ (Fin D))
    (a b α : ℂ) :
    act U (v+α • w) =
      (a • v+(α*b) • w)+(residue U a v+α • residue U b w) := by
  rw [map_add,map_smul,residue,residue,smul_sub,mul_smul]
  abel

/-- After subtracting the phase-only prediction, the nonquadratic contribution
consists exactly of the crossed inner product. -/
theorem centered (hu : U ∈ unitaryGroup _ ℂ) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (ho : ⟪v,w⟫_ℂ=0) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hα : ‖α‖ = 1) :
    let r := residue U a v + α • residue U b w
    4*(probability U v w α - prediction a b α) =
      (‖⟪v+w,r⟫_ℂ‖^2-‖r‖^2)+2*(⟪(α*b) • v+a • w,r⟫_ℂ).re := by
  intro r
  have hh := pair_norm hv hw ho (norm_one (α:=ℂ)) hα
  rw [one_smul] at hh
  have hz : ‖a • v+(α*b) • w+r‖^2 = ‖a • v+(α*b) • w‖^2 := by
    rw [← separate,act_unitary hu,hh,pair_norm hv hw ho ha (by rw [norm_mul,hα,hb,mul_one])]
  have he := expansion (v+w) _ _ hz
  rw [swap_coefficients hv hw ho,pair_amplitude hv hw ho] at he
  rw [probability_eq,prediction,separate U v w a b]
  unfold r at *
  linarith only [he]

/-- Both test probabilities, including the quadrature input, are within four
times the sum of the two unmatched weights. The state can leave this plane. -/
theorem estimate (hu : U ∈ unitaryGroup _ ℂ) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (ho : ⟪v,w⟫_ℂ=0) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hα : ‖α‖ = 1)
    (hv₀ : act U v₀ = a • v₀) (hv₁ : act U v₁ = b • v₁) :
    |probability U v w α - prediction a b α| ≤
      4*(‖remainder v₀ v‖^2+‖remainder v₁ w‖^2) := by
  have hi := pair_norm hv hw ho (norm_one (α:=ℂ)) (norm_one (α:=ℂ))
  simp only [one_smul] at hi
  obtain ⟨hp,hp'⟩ := components hu ha hv₀ v
  obtain ⟨hq,hq'⟩ := components hu hb hv₁ w
  obtain ⟨ht,ht'⟩ := combined hα hp hq
  have hg := (quadratic hi _).trans ht
  have hl := linear hu ho ha hb hα
  have he := centered hu hv hw ho ha hb hα
  dsimp only at he
  obtain ⟨h₁,h₂⟩ := abs_le.mp hg
  obtain ⟨h₃,h₄⟩ := abs_le.mp hl
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,he,hp',hq',ht']

end Readout

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
