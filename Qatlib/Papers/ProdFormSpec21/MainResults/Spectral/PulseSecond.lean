/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Pulse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second differences of the two-pulse interpolation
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
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Set
open scoped Topology


/-- Varying a single pulse duration has an error bounded
by the absolute increment times the generator norm. -/
theorem time_change (hf : F.IsHermitian) (s : ℝ) (hh : 0 ≤ h) :
    ‖HamiltonianEvolution F (s+h) - HamiltonianEvolution F s‖ ≤ h*‖F‖ := by
  rw [hamiltonianEvolution_add,← mul_sub_one,
    CStarRing.norm_mem_unitary_mul _ (hamiltonianEvolution_unitary hf s)]
  exact identity_distance hf hh

/-- Difference of the two-pulse rates, estimated directly
on the left and right unitary factors. -/
theorem pulse_rate_change (hf : F.IsHermitian) (hg : G.IsHermitian)
    (δ s : ℝ) (hh : 0 ≤ h) :
    ‖pulseRate F G δ (s+h)-pulseRate F G δ s‖ ≤ h*(‖F‖+‖G‖)*‖F-G‖ := by
  let U := HamiltonianEvolution F (δ-(s+h))
  let V := HamiltonianEvolution F (δ-s)
  let W := HamiltonianEvolution G (s+h)
  let Z := HamiltonianEvolution G s
  have hd : ‖U-V‖ ≤ h*‖F‖ := by
    unfold U V
    rw [norm_sub_rev,show δ-s = δ-(s+h)+h by ring]
    exact time_change hf _ hh
  have he : ‖W-Z‖ ≤ h*‖G‖ := time_change hg _ hh
  have hv : V ∈ unitaryGroup (Fin D) ℂ := hamiltonianEvolution_unitary hf _
  have hw : W ∈ unitaryGroup (Fin D) ℂ := hamiltonianEvolution_unitary hg _
  have ha : U*(G-F)*W-V*(G-F)*Z = (U-V)*(G-F)*W + V*((G-F)*(W-Z)) := by noncomm_ring
  rw [pulseRate,pulseRate,← rotate_sub,rotate_norm]
  change ‖U*(G-F)*W-V*(G-F)*Z‖ ≤ _
  rw [ha]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ hw,CStarRing.norm_mem_unitary_mul _ hv]
  have hn : ‖G-F‖ ≤ ‖F-G‖ := (norm_sub_rev G F).le
  exact (add_le_add (mul_bound hd hn) (mul_bound hn he)).trans_eq (by ring)

/-- A uniform second-difference estimate for the actual
Trotterized interpolation. -/
theorem pulse_second (hf : F.IsHermitian) (hg : G.IsHermitian)
    (δ s : ℝ) (hh : 0 ≤ h) :
    ‖(pulse F G δ (s+h+h)-pulse F G δ (s+h)) -
      (pulse F G δ (s+h)-pulse F G δ s)‖ ≤ h^2*(‖F‖+‖G‖)*‖F-G‖ := by
  have hs : s ≤ s+h := le_add_of_nonneg_right hh
  have hh' := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u (_ : u ∈ Icc s (s+h)) => (((pulse_derivative F G δ (u+h)).comp_add_const u h).sub
      (pulse_derivative F G δ u)).hasDerivWithinAt)
    (C := h*(‖F‖+‖G‖)*‖F-G‖) (fun u _ => pulse_rate_change hf hg δ u hh)
    (s+h) ⟨hs,le_rfl⟩
  exact hh'.trans_eq (by ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
