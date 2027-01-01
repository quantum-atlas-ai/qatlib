/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseBudget.Remark

@[expose] public section

/-!
# Separate polynomials for the input size and logarithmic accuracy
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SparseBudget

open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseData
  (Instance blank lists device precision factor)
open Qatlib.Papers.LindbladSim16.MainResults.SlotTerms (count overhead)
open Qatlib.Papers.LindbladSim16.MainResults.SparseProgram (steps)
open Qatlib.Papers.LindbladSim16.MainResults.Circuit (segments segments_pos)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (allowance iterations slots)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (depth)
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary
  (length scale accuracy budget area letters storage rejection)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable {D d n m q l b h u r s : ℕ} {S τ t ε : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Relative (Plan Legal gates calls output)
open Polynomial

/-- A natural-coefficient polynomial is submultiplicative on
natural arguments. Multiplying two evaluations includes every
diagonal product with at least its original coefficient. -/
theorem separate (P : Polynomial ℕ) (x y : ℕ) :
    P.eval (x*y) ≤ P.eval x*P.eval y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add,eval_add,eval_add]
    exact (Nat.add_le_add hp hq).trans (by nlinarith)
  | monomial i a =>
    rw [eval_monomial,eval_monomial,eval_monomial,mul_pow]
    refine (Nat.mul_le_mul_right _ (show a ≤ a*a by nlinarith)).trans_eq ?_
    ring

/-- Polynomial dependence on the number of jump labels and
polylogarithmic dependence on inverse tolerance are separate. -/
theorem section_five (v : Fin D ≃ Reg n) (m d : ℕ) (hS : 0 < S)
    (ht : 0 ≤ t) (he : 0 < ε) (hs : 1 ≤ t*S) :
    let τ := t*S
    let l := precision n m τ ε
    let Q := device v m d S l
    ∃ (w : ℕ) (gs : Plan Q (w+n)), Legal gs ∧
      ((gates gs + calls gs:ℕ):ℝ) ≤ τ * ((polynomial.eval (n+d+m+5) : ℕ):ℝ) *
        ((polynomial.eval (⌈Real.log (τ/ε)⌉₊+1) : ℕ):ℝ) ∧
      ∀ ω, finiteDiamondNorm (Circuit.discard (output v w gs ω) - ω.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro τ l Q
  obtain ⟨w,gs,hl,hg,hx⟩ := remark v m d hS ht he hs
  refine ⟨w,gs,hl,hg.trans ?_,hx⟩
  rw [mul_assoc τ,←Nat.cast_mul]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (zero_le_one.trans hs)
  refine le_trans ?_ (separate polynomial _ _)
  rw [SparseBudget.eval,SparseBudget.eval]
  apply price_mono
  nlinarith

/-- Eq. (13) when the jump count is bounded by a specified
polynomial in n+d. This restriction matters for the query bound. -/
theorem restricted (v : Fin D ≃ Reg n) (M : Polynomial ℕ) (hm : m ≤ M.eval (n+d))
    (hS : 0 < S) (ht : 0 ≤ t) (he : 0 < ε) (hs : 1 ≤ t*S) :
    let τ := t*S
    let l := precision n m τ ε
    let Q := device v m d S l
    ∃ (w : ℕ) (gs : Plan Q (w+n)), Legal gs ∧
      ((gates gs + calls gs:ℕ):ℝ) ≤
        τ * (((polynomial.comp (X+M+5)).eval (n+d) : ℕ):ℝ) *
        ((polynomial.eval (⌈Real.log (τ/ε)⌉₊+1) : ℕ):ℝ) ∧
      ∀ ω, finiteDiamondNorm (Circuit.discard (output v w gs ω) - ω.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro τ l Q
  obtain ⟨w,gs,hl,hg,hx⟩ := section_five v m d hS ht he hs
  refine ⟨w,gs,hl,hg.trans ?_,hx⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ?_) (zero_le_one.trans hs)) (Nat.cast_nonneg _)
  rw [eval_comp,eval_add,eval_add,eval_X,eval_ofNat,SparseBudget.eval,SparseBudget.eval]
  exact price_mono (by omega)

end Qatlib.Papers.LindbladSim16.MainResults.SparseBudget
