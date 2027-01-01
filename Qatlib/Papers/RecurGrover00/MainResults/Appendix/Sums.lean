/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Modes.System

@[expose] public section

/-!
# Direct finite estimates for (A1)–(A4)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Appendix

open Component Modes Word
open Qatlib.Foundations.PureStateMath
open Real (sqrt)
open Finset
variable {M L I : Type} [Fintype M] [Fintype L] [Fintype I]

/-- Every coordinate is bounded by the norm of its sector. -/
theorem coordinate (v : QState I) (i : I) : ‖v i‖ ≤ sqrt (mass v) := by
  apply (Real.le_sqrt (norm_nonneg _) (Component.nonneg v)).mpr
  exact single_le_sum (s := univ) (f := fun j => ‖v j‖^2)
    (fun j _ => sq_nonneg _) (mem_univ i)

/-- The overlap is bounded by the sum of the reference moduli. -/
theorem triangle (η a : QState I) (ha : mass a ≤ 1) :
    ‖overlap η a‖ ≤ ∑ i, ‖η i‖ := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul,norm_star]
  exact mul_le_of_le_one_right (norm_nonneg _)
    ((coordinate a i).trans (by simpa using Real.sqrt_le_sqrt ha))

/-- The sum-of-moduli and cardinality bounds hold for every positive
sector weight, taking any common cap on the reference moduli. -/
theorem cardinality (η a : QState I) (hw : 0 < mass η) (ha : mass a ≤ 1)
    (b : ℝ) (hb : ∀ i, ‖η i‖ ≤ b) :
    ‖mean η a‖ ≤ (∑ i, ‖η i‖)/mass η ∧
    (∑ i, ‖η i‖)/mass η ≤ Fintype.card I * b / mass η := by
  rw [mean,norm_div,Complex.norm_real,Real.norm_of_nonneg hw.le]
  refine ⟨div_le_div_of_nonneg_right (triangle η a ha) hw.le,div_le_div_of_nonneg_right ?_ hw.le⟩
  have he : (∑ i, ‖η i‖) ≤ ∑ _ : I, b := sum_le_sum fun i _ => hb i
  simpa using he

/-- The stronger bound in (A4) has constant one, even when the number
of marked states grows. The source A3 bound follows separately. -/
theorem marked (η a : QState (StateIndex M L))
    (ha : Normalized a) (hw : 0 < mass (good η)) :
    let w := mass (good η)
    ‖k η a‖ ≤ 1/sqrt w ∧ ‖k η a‖ ≤ Fintype.card M / sqrt w := by
  intro w
  have hg : mass (good a) ≤ 1 := by linarith [total a ha,Component.nonneg (bad a)]
  have hp := Real.sqrt_pos.mpr hw
  constructor
  · rw [le_div_iff₀ hp,mul_comm]
    exact mean_bound _ _ hg
  · have hh := cardinality (good η) (good a) hw hg _ (coordinate (good η))
    apply (hh.1.trans hh.2).trans
    rw [div_le_div_iff₀ hw hp,mul_assoc,Real.mul_self_sqrt hw.le]

end Qatlib.Papers.RecurGrover00.MainResults.Appendix
