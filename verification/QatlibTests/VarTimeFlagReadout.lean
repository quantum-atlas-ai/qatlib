/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.VarTimeAmpAmp10.StopModel.FlagReadout
import Qatlib.Concepts.BlockEncoding.LinearCombination
import Qatlib.Papers.VarTimeAmpAmp10.VTAAAlgorithm.RecordDrivenVariableTimeAlgorithmVari
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Consumer regression for a two-stage source with all three flag sectors occupied
at the first stage, and a coherent success output across two distinct stopping histories. -/

set_option autoImplicit false
set_option warningAsError true

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.VarTimeAmpAmp10.StopModel
open Qatlib.Papers.VarTimeAmpAmp10.VTAAAlgorithm
open Qatlib.Papers.VarTimeAmpAmp10.StopModel

namespace QatlibTests.VarTimeFlagReadout

noncomputable section

private abbrev Space := VtSpace (Fin 2)
private def initial : Space := (vtRunningFlag, 1)
private def earlyGood : Space := (vtGoodFlag, 0)
private def earlyBad : Space := (vtBadFlag, 0)
private def lateGood : Space := (vtGoodFlag, 1)

/-- The first gate reflects about the complement of the equal superposition
of the three labels it mixes. -/
private def firstGate : Matrix Space Space ℂ := fun p q =>
  (1 : Matrix Space Space ℂ) p q -
    (if (p = initial ∨ p = earlyGood ∨ p = earlyBad) ∧
        (q = initial ∨ q = earlyGood ∨ q = earlyBad) then 2 / 3 else 0)

/-- The second gate swaps the remaining running amplitude to the late good label. -/
private def secondGate : Matrix Space Space ℂ := fun p q =>
  if q = initial then (1 : Matrix Space Space ℂ) p lateGood
  else if q = lateGood then (1 : Matrix Space Space ℂ) p initial
  else (1 : Matrix Space Space ℂ) p q

private def stages : List (Matrix Space Space ℂ) := [firstGate, secondGate]

private def history : ℕ → Finset (Fin 2)
  | 0 => ∅
  | 1 => {0}
  | _ + 2 => Finset.univ

/-- Both gates preserve norm, as checked on every matrix entry of their unitary identities. -/
private theorem gates_unitary :
    firstGate ∈ Matrix.unitaryGroup Space ℂ ∧ secondGate ∈ Matrix.unitaryGroup Space ℂ := by
  constructor <;>
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] <;>
    ext ⟨i, x⟩ ⟨j, y⟩ <;>
    fin_cases i <;> fin_cases x <;> fin_cases j <;> fin_cases y <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_two, firstGate, secondGate, Matrix.one_apply,
      initial, earlyGood, earlyBad, lateGood, vtRunningFlag, vtGoodFlag, vtBadFlag,
      Complex.ext_iff, Complex.div_re, Complex.div_im]

/-- The second gate fixes both stopped labels of the first history. -/
private theorem legal : GrowingVtLegal stages history := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · intro k
    rcases k with _ | _ | k <;> simp [history]
  · intro k hk
    have h : k < 2 := hk
    interval_cases k
    · exact ⟨gates_unitary.1, by simp [reachedStoppedSet, history]⟩
    · refine ⟨gates_unitary.2, ?_⟩
      intro p hp q
      have hp' : p.2 = 0 := by simpa [reachedStoppedSet, history] using (Finset.mem_filter.mp hp).2.2
      have h₁ : p ≠ initial := fun e => by simp [e, initial] at hp'
      have h₂ : p ≠ lateGood := fun e => by simp [e, lateGood] at hp'
      change secondGate q p = _
      simp [secondGate, h₁, h₂, Matrix.one_apply]

private def afterFirst : QState Space := fun p =>
  if p = earlyGood ∨ p = earlyBad then (-2 : ℂ) / 3 else if p = initial then 1 / 3 else 0

private def afterSecond : QState Space := fun p =>
  if p = earlyGood ∨ p = earlyBad then (-2 : ℂ) / 3 else if p = lateGood then 1 / 3 else 0

/-- The exact prefix and terminal amplitudes, in execution order. -/
private theorem run_states :
    vtState stages 1 (Ket initial) = afterFirst ∧ vtState stages 2 (Ket initial) = afterSecond := by
  have h₁ : vtState stages 1 (Ket initial) = afterFirst := by
    rw [vtState, vt_prefix_step stages 0 (by decide)]
    change (firstGate * 1) *ᵥ Ket initial = afterFirst
    rw [Matrix.mul_one]
    funext ⟨i, x⟩
    rw [Qatlib.Concepts.BlockEncoding.LinearCombination.mulVec_ket_apply]
    fin_cases i <;> fin_cases x <;>
      norm_num [firstGate, Matrix.one_apply, afterFirst, initial, earlyGood, earlyBad,
        vtRunningFlag, vtGoodFlag, vtBadFlag, Complex.ext_iff, Complex.div_re, Complex.div_im]
  refine ⟨h₁, ?_⟩
  funext ⟨i, x⟩
  have h₂ : vtState stages 2 (Ket initial) = secondGate *ᵥ afterFirst := by
    rw [← h₁, vtState, vt_prefix_step stages 1 (by decide), ← Matrix.mulVec_mulVec]
    rfl
  rw [h₂]
  fin_cases i <;> fin_cases x <;>
    norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_two, secondGate, Matrix.one_apply, afterFirst, afterSecond,
      initial, earlyGood, earlyBad, lateGood, vtRunningFlag, vtGoodFlag, vtBadFlag]

/-- Every nonzero stopped or running prefix amplitude has the correct history membership. -/
private theorem supported : GrowingVtSupported stages history initial := by
  intro k hk p hne
  have h : k ≤ 2 := hk
  interval_cases k
  · simp only [vtState, vtRunMatrix, List.take_zero, List.foldl_nil, Matrix.one_mulVec] at hne
    have he : p = initial := by
      by_contra hp
      simp [Qatlib.Foundations.PureStateMath.ket_apply, hp] at hne
    subst p
    simp [initial, history]
  · rw [run_states.1] at hne
    rcases p with ⟨i, x⟩
    fin_cases i <;> fin_cases x <;>
      simp_all [afterFirst, history, initial, earlyGood, earlyBad, vtRunningFlag, vtGoodFlag, vtBadFlag]
  · rw [run_states.2] at hne
    rcases p with ⟨i, x⟩
    fin_cases i <;> fin_cases x <;>
      simp_all [afterSecond, history, earlyGood, earlyBad, lateGood, vtRunningFlag, vtGoodFlag, vtBadFlag]

/-- Both stages stop with positive probability. The exact masses are recovered from one
terminal-state measurement, through the public stopping theorem. -/
theorem two_stage_stopping_law : pstop stages initial 0 = 8 / 9 ∧ pstop stages initial 1 = 1 / 9 := by
  rw [← terminal_first_stop_mass stages history legal initial supported 0 (by decide),
    ← terminal_first_stop_mass stages history legal initial supported 1 (by decide)]
  change MeasureProb (vtState stages 2 (Ket initial)) _ = _ ∧
    MeasureProb (vtState stages 2 (Ket initial)) _ = _
  rw [run_states.2]
  have hlate : firstStopSet history 1 =
      Finset.univ.filter (fun p : Space => p.1 ≠ vtRunningFlag ∧ p.2 = 1) := by
    ext ⟨i, x⟩
    fin_cases i <;> fin_cases x <;> decide
  constructor
  · norm_num [MeasureProb, BornProb, firstStopSet, reachedStoppedSet, history, Finset.sum_filter,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, afterSecond, earlyGood,
      earlyBad, lateGood, vtRunningFlag, vtGoodFlag, vtBadFlag, Complex.norm_div]
  · rw [hlate, MeasureProb, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num [BornProb, Fin.sum_univ_two, afterSecond, earlyGood, earlyBad, lateGood,
      vtRunningFlag, vtGoodFlag, vtBadFlag, Complex.norm_div]

/-- The completed run has no running mass and has positive successful mass strictly below one. -/
private theorem terminal_masses :
    MeasureProb afterSecond (runningSet (Fin 2)) = 0 ∧
    MeasureProb afterSecond (goodSet (Fin 2)) = 5 / 9 := by
  constructor
  · rw [MeasureProb, runningSet, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num [BornProb, Fin.sum_univ_two, afterSecond, earlyGood, earlyBad, lateGood,
      vtGoodFlag, vtRunningFlag, vtBadFlag]
  · rw [MeasureProb, goodSet, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num [BornProb, Fin.sum_univ_two, afterSecond, earlyGood, earlyBad, lateGood,
      vtGoodFlag, vtBadFlag, Complex.norm_div]

/-- The source's two good amplitudes have opposite signs. Conditioning retains their
nonzero relative coherence, which an incoherent mixture of stopping stages would lose. -/
theorem two_stage_success_coherence :
    goodPayloadDensity (vtState stages 2 (Ket initial)) 0 1 = (-2 : ℂ) / 5 := by
  rw [run_states.2]
  simp only [goodPayloadDensity, terminal_masses.2]
  norm_num [afterSecond, earlyGood, earlyBad, lateGood, vtGoodFlag, vtBadFlag,
    Complex.ext_iff, Complex.div_re, Complex.div_im]

/-- A positive-mass set of actual estimation records delivers the same nonzero off-diagonal
entry as the source upon success. -/
theorem two_stage_record_conditioning :
    ∃ good : Finset (RecordDrivenRecord stages.length),
      9 / 10 ≤ ∑ ω ∈ good, recordDrivenLaw stages history initial ω ∧
      ∀ ω ∈ good,
        let out := dataVtWordState stages history initial (recordDrivenOutputWord stages.length ω)
        2 / 5 ≤ MeasureProb out (goodSet (Fin 2)) ∧
        goodPayloadDensity out 0 1 = (-2 : ℂ) / 5 := by
  have hfloor : 1 / (10 ^ 12 * (stages.length : ℝ) ^ 3) ≤
      MeasureProb (vtState stages stages.length (Ket initial)) (goodSet (Fin 2)) := by
    change 1 / (10 ^ 12 * (2 : ℝ) ^ 3) ≤ MeasureProb (vtState stages 2 (Ket initial)) _
    rw [run_states.2, terminal_masses.2]
    norm_num
  have hr := recordDrivenVariableTimeAlgorithm_answer (Fin 2) stages history legal (by decide)
    initial rfl supported (run_states.2.symm ▸ terminal_masses.1) hfloor
  obtain ⟨good, hgood, hout⟩ := hr.2.2.2
  refine ⟨good, hgood, fun ω hω => ⟨(hout ω hω).1, ?_⟩⟩
  have hpos := (show (0 : ℝ) < 2 / 5 by norm_num).trans_le (hout ω hω).1
  rw [record_driven_good_payload_density stages history initial legal rfl supported ω hpos]
  exact two_stage_success_coherence

#print axioms terminal_first_stop_mass
#print axioms good_payload_density_eq_post_measure
#print axioms record_driven_good_payload_density
#print axioms two_stage_stopping_law
#print axioms two_stage_success_coherence
#print axioms two_stage_record_conditioning

end

end QatlibTests.VarTimeFlagReadout
