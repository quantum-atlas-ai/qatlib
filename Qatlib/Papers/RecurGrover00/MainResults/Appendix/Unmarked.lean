/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Appendix.Sums
public import Qatlib.Papers.RecurGrover00.MainResults.Repair.Leading

@[expose] public section

/-!
# The overlap estimates in (A5)–(A9) under normalization
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Appendix

open Component Modes Word
open Qatlib.Foundations.PureStateMath
open Real (sqrt)
open Finset
variable {M L I : Type} [Fintype M] [Fintype L] [Fintype I]

variable (η a : QState (StateIndex M L)) (hη : Normalized η) (ha : Normalized a)

include hη in
/-- The actual total overlap splits by the marked partition. -/
theorem joint :
    overlap η a = mass (good η) * k η a + ((1-mass (good η):ℝ):ℂ) * l η a := by
  rw [show 1-mass (good η) = mass (bad η) by linarith [total η hη],k,l,recover,recover]
  unfold overlap
  rw [Fintype.sum_sum_type]
  rfl

include hη ha in
/-- The overlap with a normalized reference has modulus at most one. -/
theorem at_most_one : ‖overlap η a‖ ≤ 1 := by
  have hη' : mass η = 1 := hη
  have hh := mean_bound η a (le_of_eq (show mass a = 1 from ha))
  rwa [mean,hη',Real.sqrt_one,one_mul,Complex.ofReal_one,div_one] at hh

include hη ha in
/-- Both linear remainder estimates, with explicit constants and zero weights allowed. -/
theorem linear (hu : mass (good η) ≤ 1/2) :
    let w := mass (good η)
    ‖l η a - overlap (bad η) (bad a)‖ ≤ 2*w ∧
      ‖l η a - (overlap η a - w*k η a)‖ ≤ 2*w ∧ ‖l η a‖ ≤ 2 := by
  intro w
  have hh : ‖l η a‖ ≤ 2 :=
    Repair.unmarked_bound hu _ (Repair.scaled_means η a hη ha).2
  have hl : mass (bad η) = 1-w := by unfold w;linarith [total η hη]
  have he : l η a - overlap (bad η) (bad a) = w*l η a := by
    rw [← recover,hl,Complex.ofReal_sub,Complex.ofReal_one]
    unfold l
    ring
  have hf : l η a - (overlap η a - w*k η a) = w*l η a := by
    rw [joint η a hη,Complex.ofReal_sub,Complex.ofReal_one]
    unfold w
    ring
  rw [he,hf,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Component.nonneg _)]
  have hp : w * ‖l η a‖ ≤ 2*w := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hh (Component.nonneg _)
  exact ⟨hp,hp,hh⟩

include hη ha in
/-- (A7) and (A8) follow with the constant three, independently of both
sector dimensions. Equality in the overlap estimate is permitted. -/
theorem root (hu : mass (good η) ≤ 1/2) :
    let w := mass (good η)
    ‖l η a-overlap η a‖ ≤ 3*sqrt w ∧ ‖l η a‖ ≤ 1+3*sqrt w := by
  intro w
  have hw : 0 ≤ w := Component.nonneg _
  have ht : w ≤ sqrt w := by
    have h' : w ≤ 1/2 := hu
    nlinarith [Real.sq_sqrt hw,Real.sqrt_nonneg w]
  have hk : sqrt w * ‖k η a‖ ≤ 1 :=
    mean_bound _ _ (by linarith [total a ha,Component.nonneg (bad a)])
  have hs : ‖(w:ℂ)*k η a‖ ≤ sqrt w := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hw]
    linarith only [mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg w),
      congrArg (fun x : ℝ => x*‖k η a‖) (Real.sq_sqrt hw)]
  have hb : ‖l η a-overlap η a‖ ≤ 3*sqrt w := by
    have hx := (linear η a hη ha hu).2.1
    rw [show l η a-overlap η a = (l η a - (overlap η a - w*k η a))-w*k η a by ring]
    apply (norm_sub_le _ _).trans
    change ‖l η a - (overlap η a - w*k η a)‖ ≤ 2*w at hx
    linarith
  exact ⟨hb,by linarith [at_most_one η a hη ha,norm_sub_norm_le (l η a) (overlap η a)]⟩

end Qatlib.Papers.RecurGrover00.MainResults.Appendix
