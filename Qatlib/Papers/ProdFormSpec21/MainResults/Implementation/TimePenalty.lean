/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.ClosedTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strict separation from the unconstrained optimum of equation (48)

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


namespace Timing

open Set Filter
open scoped Topology
variable {M d c b J H : ℝ}


/-- The commutator contribution cannot reach three quarters of the endpoint distance. -/
theorem part_bound (h : F ≠ G) : 0 ≤ part F G ∧ part F G < 3*‖F-G‖/4 := by
  have hp := rate_pos h
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [part]
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  unfold rate
  linarith only [endpoint_comm F G,sq_pos_of_pos hd]

/-- The explicit difference is positive even if the commutator vanishes. -/
theorem premium (h : F ≠ G) (hg : 0 < gap) :
    49/48*(6*‖F-G‖*‖pfComm F G‖/gap^3) < price F G gap := by
  have hp := rate_pos h
  obtain ⟨hz,hu⟩ := part_bound h
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have h₁ : 0 < ‖F-G‖-4/3*part F G := by linarith only [hu]
  have h₂ : 0 < ‖F-G‖-3/4*part F G := by linarith only [hu,hd]
  have he : 8*rate F G * part F G = 3*‖pfComm F G‖ := by unfold part;field_simp
  rw [price,← mul_div_assoc]
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith only [congrArg (fun a : ℝ => a*‖F-G‖) he,mul_pos hp (mul_pos h₁ h₂)]

/-- No admissible positive time achieves the formal optimum, even up to this factor. -/
theorem penalty (h : F ≠ G) (hg : 0 < gap) (hm : 0 < M) (ht : t ∈ allowed F G M) :
    49/48*(6*‖F-G‖*‖pfComm F G‖/(M*gap^3)) < proxy F G M gap t := by
  refine lt_of_eq_of_lt ?_ ((div_lt_div_of_pos_right (premium h hg) hm).trans (above h hm hg ht))
  ring

end Timing

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
