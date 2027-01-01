/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Readout.Mixing
public import Qatlib.Papers.QAOACSP16.MainResults.Readout.Mean
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Born measurement with distinct preparation and readout costs

In Eqs. (4.20)–(4.23) the truncated cost enters the unitary,
while every monomial of the full predicate is measured. The
following identities keep those two functions separate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Readout

open Matrix PredicateFour.Typicality PredicateFour.CSPModel
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOAOrig14.MainResults

variable {V : Type} [DecidableEq V] [Fintype V]
variable (c : (V → Bool) → ℝ) (β γ : ℝ)

/-- The actual single-layer output distribution. -/
def law (x : V → Bool) := probability (OneStep.single β) (OneStep.single γ) c x

/-- Expected readout of an arbitrary observable. -/
def born (O : (V → Bool) → ℝ) := ∑ x, law c β γ x * O x

/-- The physical distribution is normalized. -/
theorem total : ∑ x, law c β γ x = 1 := probability_total _ _ _

/-- The physical probabilities are nonnegative. -/
theorem nonneg (x : V → Bool) : 0 ≤ law c β γ x := probability_nonneg _ _ _ x

/-- The uniform bounds on a predicate also hold for the measured mean. -/
theorem unit {O : (V → Bool) → ℝ} (h : ∀ x, O x ∈ Set.Icc (0:ℝ) 1) :
    born c β γ O ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨Finset.sum_nonneg fun x _ => mul_nonneg (nonneg _ _ _ x) (h x).1,
    (Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (nonneg _ _ _ x) (h x).2).trans_eq
      (total _ _ _)⟩

/-- Measurement of an arbitrary real observable on the prepared cost
state, with the entire mixer conjugation still present. -/
theorem prepared (O : (V → Bool) → ℝ) :
    (born c β γ O : ℂ) =
      star (OneStep.prepared c γ) ⬝ᵥ
      (pull (evolve β (mixer V)) (driver O) *ᵥ OneStep.prepared c γ) := by
  have he : circuit 1 (OneStep.single β) (OneStep.single γ) c =
      evolve β (mixer V) * evolve γ (driver c) := by
    rw [circuit,circuit,Matrix.one_mul]
    rfl
  rw [born,Complex.ofReal_sum]
  simp only [law,Complex.ofReal_mul]
  rw [← expectation_born,heisenberg,he]
  change star (plus V) ⬝ᵥ (pull _ (driver _) *ᵥ plus V) = _
  rw [pull_mul]
  conv_lhs =>
    arg 2
    rw [pull,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec,← Matrix.star_mulVec]
  rfl

/-- The contribution of one chosen subset of spins before the sum
over the Y positions of the measured character. -/
def term (γ : ℝ) (S F : Finset V) :=
  mean uniformCube fun x => (charFun S x : ℂ) * OneStep.phase c γ x (flip F x)

/-- Exact phase-difference expansion for each monomial in a predicate. -/
theorem expansion (S : Finset V) :
    (born c β γ (charFun S) : ℂ) = ∑ F ∈ S.powerset, weight β S F * term c γ S F := by
  rw [prepared,dotProduct]
  simp only [action,term,← register,OneStep.avg,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply]
  calc
    _ = (charFun S x : ℂ) * weight β S F *
        (star (OneStep.prepared c γ x) * OneStep.prepared c γ (flip F x)) := by ring
    _ = _ := by rw [OneStep.density];ring

/-- Every nonconstant monomial of the actual predicate contributes
to the excess above its uniform-assignment mean. -/
theorem excess (P : Predicate V) :
    born c β γ P.val - constraintMean P =
      ∑ S ∈ P.scope.powerset.erase ∅, Walsh.coeff P.val S * born c β γ (charFun S) := by
  have he : born c β γ P.val =
      ∑ S ∈ P.scope.powerset, Walsh.coeff P.val S * born c β γ (charFun S) := by
    simp only [born,Finset.mul_sum]
    rw [Finset.sum_comm (s := P.scope.powerset)]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_lhs => arg 2; rw [← Walsh.expansion P x]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he,← Finset.sum_erase_add _ _ (show ∅ ∈ P.scope.powerset by simp),Walsh.empty]
  simp only [born,charFun,Finset.prod_empty,mul_one,total,constraintMean,add_sub_cancel_right]

end Qatlib.Papers.QAOACSP16.MainResults.Readout
