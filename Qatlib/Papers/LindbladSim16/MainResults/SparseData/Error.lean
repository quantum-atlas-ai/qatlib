/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseData.Precision
public import Qatlib.Papers.LindbladSim16.MainResults.FlowPerturbation.Limit

@[expose] public section

/-!
# Spending half the error budget on the finite query precision
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseData

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists (Slots)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count overhead)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (Spec)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable {D d n m b a l : ℕ} {S t ε τ : ℝ}

variable (v : Fin D ≃ Reg n) (l : ℕ) (hS : 0 < S) (ω : Instance D m d S)

theorem hamiltonian_error :
    ‖(lists v l hS ω).spec.ham - ω.spec.ham‖ ≤ loss D l * S :=
  SlotTerms.error v (scale S) l input none ω (scale_pos hS none) (bound ω none)

theorem jump_error (j : Fin m) :
    ‖(lists v l hS ω).spec.jump j - ω.spec.jump j‖ ≤ loss D l * Real.sqrt S :=
  SlotTerms.error v (scale S) l input (some j) ω (scale_pos hS _) (bound ω _)

theorem jump_term (hl : loss D l ≤ 1) (j : Fin m) :
    FlowPerturbation.term ((lists v l hS ω).spec.jump j) (ω.spec.jump j) ≤
      3 * loss D l * S := by
  let A := (lists v l hS ω).spec.jump j
  let B := ω.spec.jump j
  have he : ‖A-B‖ ≤ loss D l * Real.sqrt S := jump_error v l hS ω j
  have hb : ‖B‖ ≤ Real.sqrt S := bound ω (some j)
  have hu : ‖A-B‖ ≤ Real.sqrt S :=
    he.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hl)
  have ha : ‖A‖ + ‖B‖ ≤ 3*Real.sqrt S := by
    linarith only [hb,hu,norm_sub_norm_le A B]
  refine (mul_le_mul ha he (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show 3*Real.sqrt S*(loss D l*Real.sqrt S) = 3*loss D l*Real.sqrt S^2 by ring,
    Real.sq_sqrt hS.le]

theorem distance (hl : loss D l ≤ 1) :
    FlowPerturbation.distance (lists v l hS ω).spec ω.spec ≤
      8*((m:ℝ)+1)*loss D l*S := by
  have hj := Finset.sum_le_sum (s:=Finset.univ) fun j _ => jump_term v l hS ω hl j
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hj
  have hr := loss_nonneg D l
  unfold FlowPerturbation.distance FlowPerturbation.jumps
  linarith only [hamiltonian_error v l hS ω,hj,
    show 0 ≤ loss D l*S by positivity,show 0 ≤ (m:ℝ)*loss D l*S by positivity]

/-- A single precision chosen from the known Eq. (12) budget works
uniformly for all sparse inputs and at every nonnegative time. -/
theorem perturbation (ht : 0 ≤ t) (he : 0 < ε) :
    let b := precision n m (t*S) ε
    finiteDiamondNorm ((lists v b hS ω).spec.flow t ht - ω.spec.flow t ht) ≤
      ENNReal.ofReal (ε/2) := by
  intro b
  refine (FlowPerturbation.flow_diamond _ _ ht).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_left (distance v b hS ω (small v m _ _)) ht).trans ?_
  exact (show t*(8*((m:ℝ)+1)*loss D b*S) = t*S*(8*((m:ℝ)+1)*loss D b) by ring).le.trans
    (allocation v m _ he)

end Qatlib.Papers.LindbladSim16.MainResults.SparseData
