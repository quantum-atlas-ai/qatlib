/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.PreparedReadout.PreparedAmplitudeEstimation
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.BitSampledPreparedSearch
public import Qatlib.Concepts.Search.Walks.WalkSearch.QuantumAccess.GeometricSearchBudget
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.RandomizedExecution
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.FiniteStoppingTail
public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.PayoffMedian.SignedCenteredQuantumMean
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.PilotVariance.UnknownVariancePilot
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.Theorem3QSearchStat
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.Theorem3QSearchQuan
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.AmplitudeReadoutCore
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.AmplitudeReadout
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.Theorem15ApproxCountStat
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.Theorem15ExpectedCostStat
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.Theorem17Stat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.SearchProgram

@[expose] public section

/-!
# Finite quantum-search loops

This module defines `windowLoop`, a finite sequence of search rounds that stops at the first
successful outcome and adds the two ledgers of failed rounds to subsequent costs.
`sourceQSearchLoop` specializes it to the source rounds used for amplitude-amplification search
[BrassardEtAl2002].

The support lemmas show that any returned index belongs to the marked set, first for an
individual `windowRound` and then for the entire loop.

## Main statements

* `windowLoop_zero_eq` and `windowLoop_succ_eq`: the defining loop equations.
* `windowRound_shape`: every successful round output is marked.
* `windowLoop_shape` and `sourceLoop_shape`: preservation of marked-output correctness through
  finite execution.

## References

* [Brassard et al., 2002][BrassardEtAl2002]
-/

set_option backward.isDefEq.respectTransparency false

open Qatlib
open Matrix
open scoped ENNReal Classical
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTQSearch
open Qatlib
open Qatlib
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.BHMTTh17
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {I : Type} [Fintype I] [DecidableEq I]

open Qatlib.Concepts.LinearLearning.ConcisePipeline

namespace Qatlib.Concepts.AEMeanReadout.LocalAEBackend

/-- Runs at most T rounds starting at round off + 1, stopping on the first successful outcome
and adding the two ledgers across failed rounds. With zero rounds it returns `none` and two
zero costs. -/
noncomputable def windowLoop {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ) (j₀ : I) (S : Finset I)
    (round : ℕ → PMF (Option I × ℕ × ℕ)) : ℕ → ℕ → PMF (Option I × ℕ × ℕ)
  | 0, _ => PMF.pure (none, 0, 0)
  | T + 1, off =>
      (round (off + 1)).bind fun out =>
        match out.1 with
        | some _ => PMF.pure out
        | none =>
            (windowLoop A hA j₀ S round T (off + 1)).map fun r =>
              (r.1, r.2.1 + out.2.1, r.2.2 + out.2.2)

/-- The finite search loop obtained by using `sourceQSearchRound` as the round distribution. -/
noncomputable def sourceQSearchLoop {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ) (j₀ : I) (S : Finset I) :
    ℕ → ℕ → PMF (Option I × ℕ × ℕ) :=
  windowLoop A hA j₀ S (sourceQSearchRound A hA j₀ S)

/-- A window loop with zero remaining rounds is the point mass at `none` with both ledgers zero. -/
theorem windowLoop_zero_eq {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ) (j₀ : I) (S : Finset I)
    (round : ℕ → PMF (Option I × ℕ × ℕ)) (off : ℕ) :
    windowLoop A hA j₀ S round 0 off = PMF.pure (none, 0, 0) := rfl

/-- A nonempty window loop executes the next round, returns immediately on success, and
otherwise runs the remaining rounds with the failed round's costs added. -/
theorem windowLoop_succ_eq {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ) (j₀ : I) (S : Finset I)
    (round : ℕ → PMF (Option I × ℕ × ℕ)) (T off : ℕ) :
    windowLoop A hA j₀ S round (T + 1) off
      = (round (off + 1)).bind fun out =>
        match out.1 with
        | some _ => PMF.pure out
        | none =>
            (windowLoop A hA j₀ S round T (off + 1)).map fun r =>
              (r.1, r.2.1 + out.2.1, r.2.2 + out.2.2) := rfl

/-- Every supported successful output of `windowRound` belongs to the marked set, regardless of
the supplied trial distributions and ledgers. -/
theorem windowRound_shape {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ) (j₀ : I) (S : Finset I)
    (M : ℕ) (hM : 0 < M) (trial : Fin M → CostedLaw (I × ℕ))
    (ledger : Fin M → ℕ × ℕ) (out : Option I × ℕ × ℕ)
    (hout : out ∈ (windowRound A hA j₀ S M hM trial ledger).support) :
    ∀ y, out.1 = some y → y ∈ S := by
  rw [windowRound] at hout
  obtain ⟨st, hst, hout⟩ := (PMF.mem_support_bind_iff _ _ _).mp hout
  by_cases hS : st.1.1 ∈ S
  · rw [ite_eq_left hS] at hout
    have hout' : out = (some st.1.1, 1, 1) := by
      simpa [PMF.mem_support_pure_iff] using! hout
    subst hout'
    intro y hy
    rw [← Option.some.inj hy]
    exact hS
  · rw [ite_eq_right hS] at hout
    obtain ⟨j, hj, hout⟩ := (PMF.mem_support_bind_iff _ _ _).mp hout
    obtain ⟨st2, hst2, hout⟩ := (PMF.mem_support_bind_iff _ _ _).mp hout
    have hout' : out = (if st2.1.1 ∈ S then some st2.1.1 else none,
        (ledger j).1, (ledger j).2) := by
      simpa [PMF.mem_support_pure_iff] using! hout
    subst hout'
    intro y hy
    by_cases h2 : st2.1.1 ∈ S
    · rw [ite_eq_left h2] at hy
      rw [← Option.some.inj hy]
      exact h2
    · rw [ite_eq_right h2] at hy
      exact absurd hy (by simp)

/-- If every round returns only marked indices on success, every supported successful output of
the finite window loop is also marked. -/
theorem windowLoop_shape {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ) (j₀ : I) (S : Finset I)
    (round : ℕ → PMF (Option I × ℕ × ℕ))
    (hround : ∀ l out, out ∈ (round l).support → ∀ y, out.1 = some y → y ∈ S) :
    ∀ (T off : ℕ) (out : Option I × ℕ × ℕ),
      out ∈ (windowLoop A hA j₀ S round T off).support →
      ∀ y, out.1 = some y → y ∈ S := by
  intro T
  induction T with
  | zero =>
    intro off out hout y hy
    rw [windowLoop_zero_eq] at hout
    have hout' : out = (none, 0, 0) := by
      simpa [PMF.mem_support_pure_iff] using! hout
    subst hout'
    exact absurd hy (by simp)
  | succ T ih =>
    intro off out hout y hy
    rw [windowLoop_succ_eq] at hout
    obtain ⟨out1, hout1, hout2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hout
    obtain ⟨o1, o2, o3⟩ := out1
    cases o1 with
    | none =>
      obtain ⟨r, hr, hgr⟩ := (PMF.mem_support_map_iff _ _ _).mp hout2
      refine ih (off + 1) r hr y ?_
      have hout1' : out.1 = r.1 := by rw [← hgr]
      rw [← hout1']
      exact hy
    | some z =>
      have hpure : out ∈ (PMF.pure (some z, o2, o3)).support := hout2
      have hout2' : out = (some z, o2, o3) := by
        simpa [PMF.mem_support_pure_iff] using! hpure
      subst hout2'
      exact hround (off + 1) _ hout1 y hy

/-- Every supported successful output of a finite source quantum-search loop belongs to the
marked set. -/
theorem sourceLoop_shape (A : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j₀ : I) (S : Finset I) :
    ∀ (T off : ℕ) (out : Option I × ℕ × ℕ),
      out ∈ (sourceQSearchLoop A hA j₀ S T off).support →
      ∀ y, out.1 = some y → y ∈ S :=
  windowLoop_shape A hA j₀ S (sourceQSearchRound A hA j₀ S) fun l out hout =>
    windowRound_shape A hA j₀ S (qSearchWindow l) (qSearchWindow_pos l) _ _ out hout
end Qatlib.Concepts.AEMeanReadout.LocalAEBackend
