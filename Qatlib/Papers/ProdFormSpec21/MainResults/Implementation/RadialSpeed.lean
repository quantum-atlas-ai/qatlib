/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.RadialPulse
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.ClosedTime
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounds from the two endpoint matrices and the actual small-step domain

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


namespace Radial

open Set Filter MeasureTheory
open scoped Topology
variable {P Q R S U V W X Y Z F₁ F₂ G₁ G₂ : Matrix (Fin D) (Fin D) ℂ}
variable {p q w M d c b z ρ τ : ℝ}
variable {f g f₁ f₂ f₃ K K₁ K₂ : ℝ → Matrix (Fin D) (Fin D) ℂ}


/-- An upper bound for both endpoint norms as well as their difference. -/
def radius (F G : Matrix (Fin D) (Fin D) ℂ) := ‖F‖ + ‖F-G‖

/-- The same scale controls both norms, all convex combinations and the difference. -/
theorem radius_bounds (F G : Matrix (Fin D) (Fin D) ℂ) :
    ‖F‖ ≤ radius F G ∧ ‖G‖ ≤ radius F G ∧ ‖F-G‖ ≤ radius F G := by
  unfold radius
  refine ⟨le_add_of_nonneg_right (norm_nonneg _),?_,le_add_of_nonneg_left (norm_nonneg _)⟩
  simpa using norm_sub_le F (F-G)

/-- The physical short-step hypothesis implies a strict upper bound for the scaled radius. -/
theorem short (hy : 0 < y) (hb : Timing.rate F G*y < 1/4) : radius F G*y < 1/4 := by
  unfold radius
  unfold Timing.rate at hb
  linarith only [hb,mul_nonneg (norm_nonneg (F-G)) hy.le]

/-- Middle directions are bounded without any derivative assumptions on the effective path. -/
theorem directions (F G : Matrix (Fin D) (Fin D) ℂ) :
    ‖axis F G‖ = ‖F-G‖ ∧ ‖arc F G‖ ≤ 2*radius F G*‖axis F G‖ := by
  obtain ⟨hf,hg,_⟩ := radius_bounds F G
  refine ⟨by rw [axis,rotate_norm,norm_sub_rev],?_⟩
  unfold arc
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [rotate_norm,rotate_norm]
  linarith only [mul_le_mul_of_nonneg_right hf (norm_nonneg (axis F G)),
    mul_le_mul_of_nonneg_right hg (norm_nonneg (axis F G))]

/-- The change of a unitary product is controlled by the two individual changes. -/
theorem pair_change (hp : P ∈ unitaryGroup _ ℂ) (hs : S ∈ unitaryGroup _ ℂ) :
    ‖P*Q-R*S‖ ≤ ‖P-R‖+‖Q-S‖ := by
  have he : P*Q-R*S = (P-R)*S + P*(Q-S) := by
    rw [sub_mul,mul_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans_eq (by
    rw [CStarRing.norm_mul_mem_unitary _ hs,CStarRing.norm_mem_unitary_mul _ hp])

/-- Lipschitz dependence on the pulse duration in both orders. -/
theorem path_change (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hs : s ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    ‖direct F G y s-direct F G x s‖ ≤ radius F G*(y-x) ∧
    ‖reverse F G y s-reverse F G x s‖ ≤ radius F G*(y-x) := by
  have ha := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hs.2)
  have hb := mul_nonneg (sub_nonneg.mpr hxy) hs.1
  have hu := time_change hf (x-x*s) ha
  have hv := time_change hg (x*s) hb
  rw [show x-x*s+(y-x)*(1-s) = y-y*s by ring] at hu
  rw [show x*s+(y-x)*s=y*s by ring] at hv
  have hc : ‖head F y s-head F x s‖ + ‖tail G y s-tail G x s‖ ≤ radius F G*(y-x) := by
    obtain ⟨h₁,h₂,_⟩ := radius_bounds F G
    unfold head tail
    linarith only [hu,hv,mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb]
  constructor
  · exact (pair_change (hamiltonianEvolution_unitary hf _) (hamiltonianEvolution_unitary hg _)).trans hc
  rw [add_comm] at hc
  exact (pair_change (hamiltonianEvolution_unitary hg _) (hamiltonianEvolution_unitary hf _)).trans hc

/-- Both chronological orders stay inside the open one-quarter ball. -/
theorem neighbourhood (hf : F.IsHermitian) (hg : G.IsHermitian)
    (hs : s ∈ Icc (0:ℝ) 1) (hy : 0 < y) (hb : radius F G*y < 1/4) :
    ‖direct F G y s-1‖ < 1/4 ∧ ‖reverse F G y s-1‖ < 1/4 := by
  obtain ⟨h₁,h₂⟩ := path_change hf hg hs hy.le
  have hh : head F 0 s = 1 := by simp [head,hamiltonianEvolution_zero]
  have ht : tail G 0 s = 1 := by simp [tail,hamiltonianEvolution_zero]
  simp only [direct,reverse,hh,ht,mul_one,sub_zero] at h₁ h₂
  exact ⟨h₁.trans_lt hb,h₂.trans_lt hb⟩

end Radial

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
