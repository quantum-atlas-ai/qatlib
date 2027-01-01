/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.AmplifiedReadout
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Which ancillary value accompanies the exact marked output

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
We examine the reverse preparation proposed in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Transfer

open Finset Filter Resolvent Matrix
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n]

open Qatlib.Concepts.AmplitudeCore.AmplifyCore
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.ExactAmplification
open Qatlib.Concepts.AmplitudeCore.AmplifyCore.zoo_amplitude_amplification_known_a_exact
open scoped InnerProductSpace

/-- The exact rotation places the entire output in the flagged
component of the marked subspace. -/
theorem exact_flag {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (A : X ≃ₗᵢ[ℂ] X) (e : X) (P : X →L[ℂ] X)
    {p : ℝ} (hp : 0 < p) (hu : p < 1) (he : ‖A e‖ = 1)
    (hi : P (P (A e)) = P (A e)) (ht : inner ℂ (A e) (P (A e)) = (p:ℂ)) :
    (ExactAmplification.run A e P (design p).1 (design p).2).1 = 0 := by
  obtain ⟨ha,hb,hr,hr',hs,hm,_⟩ := parameters p hp hu
  let c := Real.sqrt (1-ratio p)
  let s := Real.sqrt (ratio p)
  let v := A e
  let good : X × X := (0,(s:ℂ) • P v)
  let rest : X × X := ((c:ℂ) • v,(s:ℂ) • (v-P v))
  have hx : c^2+s^2 = 1 := by
    rw [show c^2 = 1-ratio p from Real.sq_sqrt (sub_nonneg.mpr hr'),
      show s^2 = ratio p from Real.sq_sqrt hr,sub_add_cancel]
  have hy : Real.sin (angle p)^2 = s^2*p := by
    rw [show s^2 = ratio p from Real.sq_sqrt hr,hs]
  have hc : Real.cos (angle p)^2 = 1-s^2*p := by
    linarith [Real.sin_sq_add_cos_sq (angle p)]
  have hs' := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hc' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hb⟩
  obtain ⟨hg,hd⟩ := action v P c s p he hi ht hx
  have hrot := rotation (operator v P c s) good rest (angle p) (s^2*p)
    hy hc hs'.ne' hc'.ne' hg hd (iterations p)
  have hv : good+rest = ((c:ℂ) • v,(s:ℂ) • v) := by
    apply Prod.ext <;> dsimp [good,rest] <;> module
  rw [hv,hm,Real.cos_pi_div_two,zero_div,Complex.ofReal_zero,zero_smul,add_zero] at hrot
  simp only [design,ite_eq_right hu.ne,execution A e P _ hr hr']
  exact congrArg Prod.fst hrot |>.trans (by simp [good])

/-- For a nontrivial amplification instance the bit is fixed to one
without needing to learn a mark-dependent single-qubit state. -/
theorem flag_one {γ t : ℝ} (w : V n d) (hp : 0 < success γ w t) (hu : success γ w t < 1) :
    (amplifiedState γ w t).1 = 0 := by
  unfold amplifiedState
  rw [walkDesign_at γ w t]
  apply exact_flag _ _ _ hp hu (prepareWalk_normalized γ w t) (markedProjection_twice w _)
  rw [markedProjection_inner,prepared_signal,success]

end Qatlib.Papers.SpatialSearch03.MainResults.Transfer
