/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalBudget.Price

@[expose] public section

/-!
# Ordinary simulation of a local generator with arbitrary input lengths
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalBudget

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Native (factor)
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary
  (scale accuracy length time_ge time_pos precision_pos length_gt denominator)

variable {x y a b c t ε : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.LocalPauli (width)
open Qatlib.Papers.LindbladSim16.MainResults.LocalLists (Data Form overhead)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Lists)
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary (Achieves)
open Polynomial

variable {D n k p m q : ℕ} {v : Fin D ≃ Reg n}

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable (L : Data v k p m)

/-- Uniform regularized upper bound using only the original local
norm for time. The classical input is explicit, and the resulting
ordinary gate list uses no oracle. -/
theorem all_times (ht : 0 ≤ t) (he : 0 < ε) :
    let τ := t*L.size
    ∃ (w : ℕ) (gs : List (ReflectionGate (w+n))), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      (GateCount (reflectionCompile gs):ℝ) ≤
        (((price k).eval n:ℕ):ℝ)/16 * factor (scale τ) (accuracy ε) ∧
      finiteDiamondNorm (Circuit.discard (Native.output v w gs) - L.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro τ
  obtain ⟨R,hf,_,_,_,hr,hs⟩ := L.compressed
  obtain ⟨w,gs,hl,hq,hg,hx⟩ := (Ordinary.universal R v hf.product ht he).mono
    (account L ht he hs)
  rw [hr t ht] at hx
  exact ⟨w,gs,hl,hq,hg,hx⟩

/-- A replacement for the failed gate count in Corollary 2. The
polynomial is fixed by the support bound k, independently of both
input lengths, all supports and all matrix entries. The time parameter
uses exactly Eq. (10). -/
theorem local_bound (ht : 0 ≤ t) (he : 0 < ε)
    (hs : 1 ≤ t*L.size) (hx : 1 < Real.log (t*L.size/ε)) :
    let τ := t*L.size
    ∃ (w : ℕ) (gs : List (ReflectionGate (w+n))), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      (GateCount (reflectionCompile gs):ℝ) ≤
        (((price k).eval n:ℕ):ℝ)*(τ*Real.log (τ/ε)^2/Real.log (Real.log (τ/ε))) ∧
      finiteDiamondNorm (Circuit.discard (Native.output v w gs) - L.spec.flow t ht) ≤
        ENNReal.ofReal ε := by
  intro τ
  rcases le_total ε 2 with hu|hu
  · obtain ⟨w,gs,hl,hq,hg,hw⟩ := all_times L ht he
    refine ⟨w,gs,hl,hq,hg.trans ?_,hw⟩
    exact (mul_le_mul_of_nonneg_left (Ordinary.regular hs he hu hx)
      (show 0 ≤ (((price k).eval n:ℕ):ℝ)/16 by positivity)).trans_eq
        (by unfold τ Native.factor; ring)
  · obtain ⟨R,_,hr,_⟩ := L.original
    have hf : 0 ≤ factor τ ε := (mul_nonneg (zero_le_one.trans hs) (zero_lt_one.trans hx).le).trans
      (Native.factor_lower (zero_le_one.trans hs) hx)
    have ha : Achieves R v t ht ε ((((price k).eval n:ℕ):ℝ)*factor τ ε) :=
      Ordinary.achieves (Ordinary.identity v)
        (by rw [Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg _) hf) (Ordinary.vacuous R ht hu)
    obtain ⟨w,gs,hl,hq,hg,hw⟩ := ha
    rw [hr] at hw
    exact ⟨w,gs,hl,hq,hg,hw⟩

end Qatlib.Papers.LindbladSim16.MainResults.LocalBudget
