/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.State
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A unitary variation formula on the exact physical trajectory
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang
open Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {I : Type} [Fintype I] [DecidableEq I]


/-- Differentiating W* W = 1 on a unitary path determines the
derivative of the adjoint from any left-generator formula. -/
theorem adjoint_derivative {W : ℝ → Matrix I I ℂ} (h : ∀ s, W s ∈ Matrix.unitaryGroup I ℂ)
    {u : ℝ} {G : Matrix I I ℂ} (hw : HasDerivAt W (G * W u) u) :
    HasDerivAt (fun s => star (W s)) (-(star (W u) * G)) u := by
  have he : (fun s => star (W s)) * W = (fun _ : ℝ => 1) :=
    funext fun s => (h s).1
  have hh := hw.star.mul hw
  rw [he] at hh
  have hz := congrArg (fun A : Matrix I I ℂ => A * star (W u))
    (hh.unique (hasDerivAt_const u 1))
  simp only [add_mul,mul_assoc,(h u).2,mul_one,zero_mul] at hz
  rw [← eq_neg_of_add_eq_zero_left hz]
  exact hw.star

/-- Variation of W* exp(uH) at the specified input vector. In this
orientation the defect is applied to the exact evolved input. -/
theorem variation_derivative (xs : List (Matrix I I ℂ)) (H : Matrix I I ℂ)
    (z : Space I) (h : ∀ X ∈ xs, Xᴴ = -X) (u : ℝ) :
    HasDerivAt (fun s => onState z
      (star (suzukiExponentialWord xs s) * NormedSpace.exp (s • H)))
      (onState (onState (orbit H z u) (H - pfLeftGenerator xs u))
        (star (suzukiExponentialWord xs u))) u := by
  have ha := adjoint_derivative (fun s => pf_word_unitary xs s h)
    (pf_word_hasDerivAt_left_generator xs u)
  have he := ha.mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) H u)
  have e : -(star (suzukiExponentialWord xs u) * pfLeftGenerator xs u) *
      NormedSpace.exp (u • H) + star (suzukiExponentialWord xs u) *
      (H * NormedSpace.exp (u • H)) =
      star (suzukiExponentialWord xs u) *
        ((H - pfLeftGenerator xs u) * NormedSpace.exp (u • H)) := by
    noncomm_ring
  rw [e] at he
  simpa only [Function.comp_def,Pi.mul_apply,onState_mul,orbit] using!
    (onState z).hasFDerivAt.comp_hasDerivAt u he

/-- A fixed matrix acts linearly on a difference of state vectors. -/
theorem onState_sub (v w : Space I) (A : Matrix I I ℂ) :
    onState (v-w) A = onState v A - onState w A := by
  simp only [onState_eq,map_sub]

/-- A uniform defect bound measured along one exact trajectory implies
a bound on the state after a whole time step. -/
theorem variation (xs : List (Matrix I I ℂ)) (H : Matrix I I ℂ) (z : Space I)
    (h : ∀ X ∈ xs, Xᴴ = -X) {d C : ℝ} (hd : 0 ≤ d)
    (hb : ∀ u ∈ Icc 0 d, ‖onState (orbit H z u) (pfLeftGenerator xs u - H)‖ ≤ C) :
    ‖onState z (suzukiExponentialWord xs d) - orbit H z d‖ ≤ C * d := by
  have hv := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := d) (C := C)
    (fun u _ => (variation_derivative xs H z h u).hasDerivWithinAt) (by
      intro u hu
      have hs : star (suzukiExponentialWord xs u) ∈ Matrix.unitaryGroup I ℂ := by
        rw [Matrix.mem_unitaryGroup_iff,star_star]
        exact (pf_word_unitary xs u h).1
      refine (contract _ hs).trans ?_
      rw [← neg_sub,map_neg,norm_neg]
      exact hb u (Ico_subset_Icc_self hu)) d ⟨hd,le_rfl⟩
  have h0 : suzukiExponentialWord xs 0 = 1 := by simp [suzukiExponentialWord]
  simp only [h0,star_one,zero_smul,NormedSpace.exp_zero,one_mul,onState_one,sub_zero] at hv
  rw [norm_sub_rev]
  refine le_trans ?_ ((contract _ (pf_word_unitary xs d h)).trans hv)
  rw [onState_sub,
    ← onState_mul,← mul_assoc,(pf_word_unitary xs d h).2,one_mul]
  exact le_rfl

end Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory
