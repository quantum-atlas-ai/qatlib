/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Readout.Flip
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Expansion of the exact mixer for a finite character

The CSP encoding sends true to the positive spin. This accounts
for a minus sign per site relative to the original circuit's
computational-basis convention. The result holds on every ket.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Readout

open Matrix PredicateFour.CSPFamily PredicateFour.Typicality
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Papers.QAOAOrig14.MainResults

variable {V : Type} (β : ℝ)

/-- Mixer coefficient for choosing the Y factor precisely on F. -/
def weight (S F : Finset V) :=
  (Real.cos (2*β) : ℂ)^(S.card-F.card) * (-Complex.I * Real.sin (2*β))^F.card

variable [DecidableEq V]

private theorem extend_weight {S F : Finset V} {v : V} (hv : v ∉ S) (h : F ⊆ S) :
    weight β (insert v S) F = Real.cos (2*β) * weight β S F ∧
    weight β (insert v S) (insert v F) =
      -Complex.I * Real.sin (2*β) * weight β S F := by
  have hc := Finset.card_le_card h
  have hf : v ∉ F := fun hm => hv (h hm)
  simp only [weight,Finset.card_insert_of_notMem hv,Finset.card_insert_of_notMem hf,
    show S.card+1-F.card = S.card-F.card+1 by omega,Nat.add_sub_add_right,pow_succ]
  constructor <;> ring

variable [Fintype V]

private theorem pulled {v : V} {S : Finset V} (hv : v ∉ S) :
    pull (evolve β (mixer V)) (driver (charFun (insert v S))) =
      -(pull (evolve β (mixer V)) (bitZ v) *
        pull (evolve β (mixer V)) (driver (charFun S))) := by
  have h₁ : driver (charFun (insert v S)) = -(bitZ v * driver (charFun S)) := by
    rw [driver,bitZ,driver,diagonal_mul_diagonal,diagonal_neg]
    congr 1
    funext x
    change (↑(charFun (insert v S) x) : ℂ) = -(_ * _)
    rw [show charFun (insert v S) x = sgn (x v) * charFun S x from Finset.prod_insert hv]
    cases x v <;>
      simp [sgn,Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.spin]
  let U := evolve β (mixer V)
  have hu : U * Uᴴ = 1 := (evolve_unitary β mixer_hermitian).2
  rw [h₁]
  change pull U _ = -(pull U _ * pull U _)
  simp only [pull,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ,hu,Matrix.one_mul]

/-- Heisenberg form of (4.4)–(4.5), including all even and odd subsets. -/
theorem action (S : Finset V) (y : (V → Bool) → ℂ) (x : V → Bool) :
    (pull (evolve β (mixer V)) (driver (charFun S)) *ᵥ y) x =
      (charFun S x : ℂ) * ∑ F ∈ S.powerset, weight β S F * y (flip F x) := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have h : driver (charFun (∅ : Finset V)) = 1 := by
      rw [driver]
      simp [charFun]
    rw [h,pull,Matrix.mul_one,
      show (evolve β (mixer V))ᴴ * evolve β (mixer V) = 1 from
        (evolve_unitary β mixer_hermitian).1,Matrix.one_mulVec]
    simp [charFun,weight,flip_empty]
  | @insert v S hv ih =>
    rw [pulled β hv,Matrix.neg_mulVec,Pi.neg_apply,← Matrix.mulVec_mulVec,
      OneStep.spin_action,ih,ih,off_scope hv,Finset.sum_powerset_insert hv]
    have he : (Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.spin (x v) : ℂ) =
        -(sgn (x v) : ℂ) := by
      cases x v <;> norm_num [sgn,Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.spin]
    rw [he,show charFun (insert v S) x = sgn (x v) * charFun S x from Finset.prod_insert hv,
      Complex.ofReal_mul]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun F hF => ?_
    have h := Finset.mem_powerset.mp hF
    obtain ⟨hc,hs⟩ := extend_weight β hv h
    rw [hc,hs,flip_insert (fun hm => hv (h hm))]
    ring

end Qatlib.Papers.QAOACSP16.MainResults.Readout
