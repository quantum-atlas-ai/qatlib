/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapCross
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Dimension-independent Lipschitz bound for a low-energy window
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open ContinuousLinearMap
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]
variable {A B X Y : E →L[ℂ] E}


open scoped CStarAlgebra
variable [FiniteDimensional ℂ E]

private theorem separate (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (ha' : ‖A‖ ≤ 1) (hb' : ‖B‖ ≤ 1) :
    ‖A⁺*B⁻‖ ≤ ‖A-B‖/2 ∧ ‖A⁻*B⁺‖ ≤ ‖A-B‖/2 := by
  constructor
  · refine cross_bound (CFC.posPart_nonneg A) (CFC.negPart_nonneg B)
      ((CStarAlgebra.norm_posPart_le _).trans ha')
      ((CStarAlgebra.norm_negPart_le _).trans hb') ?_
    rw [mul_sub,sub_mul,mul_assoc A⁺ B,show A⁺*A = A⁺*A⁺ by
          rw [show A⁺*A = A⁺*(A⁺-A⁻) by rw [CFC.posPart_sub_negPart _ ha]]
          rw [mul_sub,CFC.posPart_mul_negPart,sub_zero],
        show B*B⁻ = -(B⁻*B⁻) by
          rw [show B*B⁻ = (B⁺-B⁻)*B⁻ by rw [CFC.posPart_sub_negPart _ hb]]
          rw [sub_mul,CFC.posPart_mul_negPart,zero_sub]]
    noncomm_ring
  · rw [norm_sub_rev]
    refine cross_bound (CFC.negPart_nonneg A) (CFC.posPart_nonneg B)
      ((CStarAlgebra.norm_negPart_le _).trans ha')
      ((CStarAlgebra.norm_posPart_le _).trans hb') ?_
    rw [mul_sub,sub_mul,mul_assoc A⁻ B,show A⁻*A = -(A⁻*A⁻) by
          rw [show A⁻*A = A⁻*(A⁺-A⁻) by rw [CFC.posPart_sub_negPart _ ha]]
          rw [mul_sub,CFC.negPart_mul_posPart,zero_sub],
        show B*B⁺ = B⁺*B⁺ by
          rw [show B*B⁺ = (B⁺-B⁻)*B⁺ by rw [CFC.posPart_sub_negPart _ hb]]
          rw [sub_mul,CFC.negPart_mul_posPart,sub_zero]]
    noncomm_ring

/-- The squared positive part is operator Lipschitz on the
self-adjoint unit ball in every finite dimension. No spectral
separation at the truncation threshold is needed. -/
theorem window_lipschitz (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (ha' : ‖A‖ ≤ 1) (hb' : ‖B‖ ≤ 1) :
    ‖A⁺*A⁺-B⁺*B⁺‖ ≤ 3*‖A-B‖ := by
  have he : A-B = A⁺-A⁻-(B⁺-B⁻) := by rw [CFC.posPart_sub_negPart _ ha,
    CFC.posPart_sub_negPart _ hb]
  have hh : A⁺*A⁺-B⁺*B⁺ =
      (A⁺*(A-B)+(A-B)*B⁺) - (A⁺*B⁻-A⁻*B⁺) := by
    rw [he]
    simp only [mul_sub,sub_mul,CFC.posPart_mul_negPart,CFC.negPart_mul_posPart]
    abel
  have hx := ((norm_mul_le A⁺ (A-B)).trans (mul_le_of_le_one_left (norm_nonneg _)
    ((CStarAlgebra.norm_posPart_le _).trans ha')))
  have hy := ((norm_mul_le (A-B) B⁺).trans (mul_le_of_le_one_right (norm_nonneg _)
    ((CStarAlgebra.norm_posPart_le _).trans hb')))
  have ht := separate ha hb ha' hb'
  rw [hh]
  apply (norm_sub_le _ _).trans
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add hx hy))
    ((norm_sub_le _ _).trans (add_le_add ht.1 ht.2))).trans_eq (by ring)

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
