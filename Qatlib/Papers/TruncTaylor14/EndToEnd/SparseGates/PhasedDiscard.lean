/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TruncTaylor14.Discard.ScheduledDiscard
public import Qatlib.Papers.TruncTaylor14.EndToEnd.SparseGates.PhasedSelect

@[expose] public section

/-!
# Reversible phased rows in the Taylor discard circuit

The Taylor word of [BerryEtAl2015Taylor], pp. 2–4, routes each term to one
Boolean control and a single address. Its coefficient gate already supplies
the Taylor phases. The row circuit therefore uses the term phase alone.

Compiling both directions of the query gives a word with a reusable answer
register. Discarding every ancillary register, including the answer, yields
the original single-segment channel on arbitrary input operators. Counts
refer to unconditional queries to the exact decomposed row table and fixed
matrix macros. Access to the original Hamiltonian and elementary gate
synthesis require additional constructions.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath renaming Ket → basisState
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CoherentSim.ResetDiscard
open Qatlib.Concepts.CoherentSim.TaylorEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.TruncTaylor14.DiscardCore

namespace Qatlib.Papers.TruncTaylor14.EndToEnd.SparseGates.PhasedSelect.Rows

variable {L N : ℕ}

/-- The exact register ordering used by the Taylor query and discard word. -/
abbrev DiscardInput (L N K : ℕ) :=
  TaylorWordLabel (Fin L) K × (Bool × (Fin L × Fin N))

/-- The answer is the only additional register needed by the compiled word. -/
abbrev DiscardWork (R : Rows L N) (K : ℕ) := R.WorkAt (DiscardInput L N K)

/-- Resolve equality on the two registers separately. With this product instance,
ordinary calls to the extended matrix operations fit the default typeclass search. -/
instance discardWorkDecidableEq (R : Rows L N) (K : ℕ) : DecidableEq (R.DiscardWork K) :=
  @instDecidableEqProd (DiscardInput L N K) R.Answer inferInstance inferInstance

/-- Separate the addressed system coordinate, leaving the Taylor label, flag
and term address unchanged. The coefficient gate handles the factor `-i`. -/
def discardLayout (L N K : ℕ) :
    Layout L N (DiscardInput L N K) (TaylorWordLabel (Fin L) K × (Bool × Fin L)) where
  axes := (taylorDiscardEquiv (Fin L) (Fin N) K).trans (Equiv.prodComm _ _)
  active x := x.2.1
  label x := x.2.2
  factor := 1
  norm_factor := norm_one

/-- The row oracle is a permutation independent of the flag and Taylor label. -/
abbrev discardQuery (R : Rows L N) (K : ℕ) := R.queryAt (discardLayout L N K)

/-- The empty answer embedding for the actual Taylor discard registers. -/
abbrev discardClean (R : Rows L N) (K : ℕ) := R.cleanAt (DiscardInput L N K)

/-- The query preserves norm on the entire extended space. -/
theorem discardQuery_unitary (R : Rows L N) (K : ℕ) :
    R.discardQuery K ∈ unitaryGroup (R.DiscardWork K) ℂ :=
  R.queryAt_unitary (discardLayout L N K)

/-- Both control settings load the column and phase for the same term and input row. -/
theorem discardQuery_load (R : Rows L N) (K : ℕ) (w : TaylorWordLabel (Fin L) K)
    (b : Bool) (j : Fin L) (i : Fin N) :
    R.discardQuery K *ᵥ basisState ((w, b, j, i), none) =
      basisState ((w, b, j, i), some (R.column j i, R.code j i)) :=
  R.queryAt_load (discardLayout L N K) _

/-- The embedding that attaches a blank answer is isometric. -/
theorem discardClean_isometry (R : Rows L N) (K : ℕ) :
    (R.discardClean K)ᴴ * R.discardClean K = 1 :=
  R.cleanAt_isometry _

private theorem discard_entry (R : Rows L N) (K : ℕ) (x y : DiscardInput L N K) :
    let p := discardLayout L N K
    taylorQuery R.matrix K y x =
      R.multiplierAt p (x, R.answerAt p x) * basisState (R.destinationAt p x) y := by
  rcases x with ⟨w, b, j, i⟩
  rcases y with ⟨v, c, k, m⟩
  dsimp only
  rw [taylorQuery, tensorGate_apply]
  by_cases hv : v = w
  · subst v
    by_cases hc : c = b
    · subst c
      cases b
      · simp [controlOracle, select, Matrix.one_apply, multiplierAt, answerAt, basisState,
          destinationAt, discardLayout, taylorDiscardEquiv]
      · by_cases hk : k = j
        · subst k
          simp [controlOracle, select, R.matrix_entry, multiplierAt, answerAt, code, basisState,
            destinationAt, discardLayout, taylorDiscardEquiv]
        · simp [controlOracle, select, hk, basisState, destinationAt, discardLayout,
            taylorDiscardEquiv]
    · simp [controlOracle, select, hc, basisState, destinationAt, discardLayout,
        taylorDiscardEquiv]
  · simp [hv, basisState, destinationAt, discardLayout, taylorDiscardEquiv]

/-- The four-instruction implementation of the Taylor query, with the control
on the two intermediate gates and the answer restored to blank. -/
theorem discard_port_clean (R : Rows L N) (K : ℕ) :
    evaluate (R.discardQuery K) (R.portWordAt (discardLayout L N K)) * R.discardClean K =
      R.discardClean K * taylorQuery R.matrix K :=
  R.portWordAt_clean (discardLayout L N K) _ (R.discard_entry K)

/-- Replace every forward or backward Taylor query by the corresponding row circuit. -/
abbrev compileDiscard (R : Rows L N) (K : ℕ) := R.compileAt (discardLayout L N K)

/-- The compiled word agrees with the Taylor word on the clean input subspace.
Each Taylor query costs two row lookups and two additional fixed macros. -/
theorem compile_discard_correct (R : Rows L N) (K : ℕ)
    (cs : List (AdjointStep (DiscardInput L N K))) :
    evaluate (R.discardQuery K) (R.compileDiscard K cs) * R.discardClean K =
      R.discardClean K * evaluate (taylorQuery R.matrix K) cs ∧
    adjointQueryCount (R.compileDiscard K cs) = 2 * adjointQueryCount cs ∧
    adjointGateCount (R.compileDiscard K cs) = adjointGateCount cs + 2 * adjointQueryCount cs ∧
    (WellFormedAdjointCircuit cs → WellFormedAdjointCircuit (R.compileDiscard K cs)) :=
  R.compileAt_correct (discardLayout L N K) _ (taylorQuery_unitary _ R.matrix_unitary K)
    (R.discard_port_clean K) cs

/-- On a blank input the compiled word has zero amplitude at every occupied
answer and the original Taylor amplitudes at the blank answer. -/
theorem compile_discard_entry (R : Rows L N) (K : ℕ)
    (cs : List (AdjointStep (DiscardInput L N K))) (x y : DiscardInput L N K) (a : R.Answer) :
    evaluate (R.discardQuery K) (R.compileDiscard K cs) (y, a) (x, none) =
      if a = none then evaluate (taylorQuery R.matrix K) cs y x else 0 := by
  have h := congrArg (fun M : Matrix (R.DiscardWork K) (DiscardInput L N K) ℂ => M (y, a) x)
    (R.compile_discard_correct K cs).1
  change (evaluate (R.discardQuery K) (R.compileDiscard K cs) *ᵥ basisState (x, none)) (y, a) =
    (R.cleanAt _ *ᵥ fun z => evaluate (taylorQuery R.matrix K) cs z x) (y, a) at h
  rw [R.cleanAt_apply] at h
  simpa [Matrix.mulVec, dotProduct, basisState] using h

/-- The actual amplified Taylor discard word, including the backward LCU body.
Each of the three bodies uses two unconditional row queries per Taylor position. -/
theorem discard_word (R : Rows L N) (h : Fin L → ℝ) (j₀ : Fin L) (K : ℕ) (τ : ℝ)
    (hτ : taylorLambda h * |τ| ≤ Real.log 2) :
    let w := sourceTaylorDiscardWord (I := Fin N) h j₀ τ K
    let cs := R.compileDiscard K w
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 6 * K ∧
    adjointGateCount cs = 12 * K + 12 ∧
    evaluate (R.discardQuery K) cs * R.discardClean K =
      R.discardClean K * evaluate (taylorQuery R.matrix K) w := by
  intro w cs
  obtain ⟨hsem, hq, hg, hw⟩ := R.compile_discard_correct K w
  let body := taylorLCUWord (I := Fin N) h j₀ τ K
  let P := rangeProjector (taylorFrame (I := Fin N) j₀ K)
  have hs := substitute_adjoint_evaluate_cost 1 body (sourceDiscardOAAWord P)
  obtain ⟨hf, hb, hbq, hbg⟩ := taylor_lcu_actual_prepare_select_and_counts_ln2
    (I := Fin N) h j₀ τ K hτ
  obtain ⟨_, hoq, hog⟩ := source_discard_oaa_semantics 1 P
  have cwq : adjointQueryCount w = 3 * K := hs.2.1.trans (by rw [hoq, hbq])
  have cwg : adjointGateCount w = 6 * K + 12 := hs.2.2.1.trans (by rw [hog, hoq, hbg]; omega)
  exact ⟨hw (hs.2.2.2 hb (source_discard_oaa_wellFormed P (rangeProjector_isOrthogonalProjector hf))),
    hq.trans (by rw [cwq]; omega), hg.trans (by rw [cwq, cwg]; omega), hsem⟩

/-- Run the compiled segment from the empty Taylor word, false flag, address
`j₀` and blank answer. Sum over every final Taylor ancilla and every answer. -/
def rowDiscardStep (R : Rows L N) (h : Fin L → ℝ) (j₀ : Fin L) (K : ℕ) (τ : ℝ) :
    Operator N →ₗ[ℂ] Operator N :=
  let w := sourceTaylorDiscardWord (I := Fin N) h j₀ τ K
  let A := evaluate (R.discardQuery K) (R.compileDiscard K w)
  ∑ a : TaylorWordLabel (Fin L) K × (Bool × Fin L), ∑ b : R.Answer,
    conjBranch (fun i j =>
      A ((a.1, a.2.1, a.2.2, i), b) ((taylorEmptyLabel (Fin L) K, false, j₀, j), none))

/-- The channel of the compiled segment agrees with the original discard step.
All branches carrying a nonblank answer vanish before the ancillary trace. -/
theorem rowDiscardStep_eq (R : Rows L N) (h : Fin L → ℝ) (j₀ : Fin L) (K : ℕ) (τ : ℝ) :
    R.rowDiscardStep h j₀ K τ = discardStep h R.matrix j₀ K τ := by
  unfold rowDiscardStep discardStep
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single none]
  · simp only [R.compile_discard_entry, ite_true]
    rfl
  · intro b _ hb
    simp only [R.compile_discard_entry, hb, ite_false]
    change conjBranch (0 : Operator N) = 0
    apply LinearMap.ext
    intro ρ
    simp
  · simp

end Qatlib.Papers.TruncTaylor14.EndToEnd.SparseGates.PhasedSelect.Rows
