/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSDPSolvers17.MainResults.MasterAlgorithm
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Correctness of the SDP master algorithm on adaptive transcripts

For Algorithm 2 of [BrandaoEtAl2019], Appendix A, a reply is either a violated constraint
or an instruction to stop. The Gibbs iterate depends on the past replies and uses the
learning rate `ε/4` from the proof around (A.5). The stopping rule is justified using
`Qatlib.Papers.QSDPSolvers17.MainResults.MasterAlgorithm.master_algorithm_soundness`.
The same rule works under a probability law on transcripts when each reached round has a
sufficiently small first-error probability. The result assumes the oracle guarantee and exact
Gibbs iterates. It does not implement the input oracles or count gates.

[arXiv:1710.02581v3](https://arxiv.org/abs/1710.02581v3)
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.QSDPSolvers17.MainResults.MasterTranscript

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixWeights.WeightsCore
open Qatlib.Papers.QSDPSolvers17.MainResults.Model
open Qatlib.Papers.QSDPSolvers17.MainResults.MasterAlgorithm
open scoped BigOperators ComplexOrder MatrixOrder

variable {m D T : ℕ}

/-- The Gibbs iterate determined by replies strictly before round `t`. The fallback index
only affects states after a stop, which the algorithm never visits. -/
noncomputable def stateAt (P : SdpInstance m D) (ε : ℝ) (fallback : Fin m)
    (reply : ℕ → Option (Fin m)) (t : ℕ) : Operator D :=
  mmwState D (fun s => P.gain ((reply s).getD fallback)) (-(ε / 4)) t

/-- A stop is valid if every constraint is satisfied within tolerance. A returned index
is valid if its constraint is violated beyond tolerance. -/
def ValidReply (P : SdpInstance m D) (ε : ℝ) (fallback : Fin m)
    (reply : ℕ → Option (Fin m)) (t : ℕ) : Prop :=
  match reply t with
  | none => ∀ j, (Matrix.trace (P.A j * stateAt P ε fallback reply t)).re ≤ P.a j + ε
  | some j => P.a j + ε < (Matrix.trace (P.A j * stateAt P ε fallback reply t)).re

/-- At its first stop the algorithm outputs an approximately feasible state. If it
uses the full horizon without a stop, its declaration of exact infeasibility is correct. -/
def CorrectOutcome (P : SdpInstance m D) (ε : ℝ) (fallback : Fin m)
    (reply : ℕ → Option (Fin m)) (T : ℕ) : Prop :=
  (∃ t : Fin T, reply t = none ∧ (∀ s < (t : ℕ), reply s ≠ none) ∧
    EpsFeasibleAt P ε (stateAt P ε fallback reply t)) ∨
  ((∀ t : Fin T, reply t ≠ none) ∧ ¬ ∃ σ, FeasibleAt P σ)

/-- Algorithm 2 is correct after at most `T` oracle calls, provided every reached reply is
valid and `T ≥ 16 log(D) / ε²`. The spectral interval and step size are those of the
matrix multiplicative weights argument in Appendix A. -/
theorem correct_outcome_of_valid_replies (P : SdpInstance m D) (ε : ℝ) (fallback : Fin m)
    (reply : ℕ → Option (Fin m)) (hD : 2 ≤ D) (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hT : 16 * Real.log D / ε ^ 2 ≤ (T : ℝ))
    (hA : ∀ j, (-1 : Operator D) ≤ P.A j ∧ P.A j ≤ 1)
    (hvalid : ∀ t : Fin T, (∀ s < (t : ℕ), reply s ≠ none) →
      ValidReply P ε fallback reply t) :
    CorrectOutcome P ε fallback reply T := by
  classical
  by_cases hstop : ∃ t : ℕ, t < T ∧ reply t = none
  · have ht := Nat.find_spec hstop
    have hbefore : ∀ s < Nat.find hstop, reply s ≠ none := by
      intro s hs hnone
      exact Nat.find_min hstop hs ⟨hs.trans ht.1, hnone⟩
    have hvalidStop : ∀ j, (Matrix.trace
        (P.A j * stateAt P ε fallback reply (Nat.find hstop))).re ≤ P.a j + ε := by
      simpa [ValidReply, ht.2] using hvalid ⟨Nat.find hstop, ht.1⟩ hbefore
    refine Or.inl ⟨⟨Nat.find hstop, ht.1⟩, ht.2, hbefore, ?_, hvalidStop⟩
    exact (matrix_mw_actual_gibbs_iterates_density D
      (fun s => P.gain ((reply s).getD fallback)) (-(ε / 4)) (Nat.find hstop)
      (by omega) (fun s => (gain_posSemidef P (hA _).2).isHermitian)).2
  · have hnone : ∀ t < T, reply t ≠ none :=
      fun t ht h => hstop ⟨t, ht, h⟩
    refine Or.inr ⟨fun t => hnone t t.isLt, fun hfeas => ?_⟩
    apply master_algorithm_soundness P ε T (fun s => (reply s).getD fallback)
      hD hε hε' hT hA hfeas
    intro t ht
    have hv := hvalid ⟨t, ht⟩ (fun s hs => hnone s (hs.trans ht))
    cases hr : reply t with
    | none => exact (hnone t ht hr).elim
    | some j =>
      simpa [ValidReply, hr, stateAt] using hv

/-- The event that round `t` is reached through valid continuing replies and its reply is
invalid. Its probability can be bounded from conditional oracle reliability on the reached
histories. -/
def FirstError (P : SdpInstance m D) (ε : ℝ) (fallback : Fin m)
    {Ω : Type*} (reply : Ω → ℕ → Option (Fin m)) (t : ℕ) : Set Ω :=
  {ω | (∀ s < t, reply ω s ≠ none ∧ ValidReply P ε fallback (reply ω) s) ∧
    ¬ ValidReply P ε fallback (reply ω) t}

/-- The actual success event of adaptive runs has probability at least `0.96` when
each round's first-error event has probability at most `1 / (25 T)`. This union bound
does not require independent oracle replies and uses the integer call horizon. -/
theorem master_success_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (P : SdpInstance m D) (ε : ℝ) (fallback : Fin m)
    (reply : Ω → ℕ → Option (Fin m)) (hD : 2 ≤ D) (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hT : 16 * Real.log D / ε ^ 2 ≤ (T : ℝ))
    (hA : ∀ j, (-1 : Operator D) ≤ P.A j ∧ P.A j ≤ 1)
    (hmeas : ∀ t : Fin T, MeasurableSet (FirstError P ε fallback reply t))
    (herr : ∀ t : Fin T, μ.real (FirstError P ε fallback reply t) ≤ 1 / (25 * (T : ℝ))) :
    (0.96 : ℝ) ≤ μ.real {ω | CorrectOutcome P ε fallback (reply ω) T} := by
  classical
  let bad := ⋃ t : Fin T, FirstError P ε fallback reply t
  have hbad : MeasurableSet bad := MeasurableSet.iUnion hmeas
  have htPos : 0 < (T : ℝ) :=
    (div_pos (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hD)))
      (sq_pos_of_pos hε)).trans_le hT
  have hmass : μ.real bad ≤ 1 / 25 := calc
    _ ≤ ∑ t : Fin T, μ.real (FirstError P ε fallback reply t) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _t : Fin T, (1 / (25 * (T : ℝ))) := Finset.sum_le_sum (fun t _ => herr t)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [htPos.ne']
  have hsubset : badᶜ ⊆ {ω | CorrectOutcome P ε fallback (reply ω) T} := by
    intro ω hω
    apply correct_outcome_of_valid_replies P ε fallback (reply ω) hD hε hε' hT hA
    intro t hbefore
    by_contra hv
    have hex : ∃ k : ℕ, ¬ ValidReply P ε fallback (reply ω) k := ⟨t, hv⟩
    have hle : Nat.find hex ≤ (t : ℕ) := Nat.find_min' hex hv
    have hpast : ∀ s < Nat.find hex, reply ω s ≠ none ∧
        ValidReply P ε fallback (reply ω) s := by
      intro s hs
      exact ⟨hbefore s (hs.trans_le hle), not_not.mp (Nat.find_min hex hs)⟩
    exact hω (Set.mem_iUnion.mpr
      ⟨⟨Nat.find hex, hle.trans_lt t.isLt⟩, hpast, Nat.find_spec hex⟩)
  have hgood := measureReal_mono (μ := μ) hsubset (measure_ne_top μ _)
  rw [measureReal_compl hbad, probReal_univ] at hgood
  linarith

end Qatlib.Papers.QSDPSolvers17.MainResults.MasterTranscript
