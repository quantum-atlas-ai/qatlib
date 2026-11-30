/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CoherentSim.ResetDiscard.EffectiveTimeDependent

@[expose] public section


namespace QatlibTests.TaylorSimulationCompletionCoreRegression
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CoherentSim.ResetDiscard
open Qatlib.Concepts.CoherentSim.TaylorEncoding

/-!
The complete model, statements, proofs and actual consumers are pending.
Import wiring is not mathematical completion evidence.

The strict consumers of the effective time-dependent (source Eq. 28) program
live below: they exercise the actual
coefficient definitions and phase diagonal, repeated-time bookkeeping,
noncanonical zero coefficients, syntactic query/macro counts, and a ceiling
grid-budget inequality. PREPARE normalization, full-word legality, its actual
compressed corner, Eq. (28) cube transport and evolution error remain open;
these tests do not execute a verified physical Taylor program. -/
set_option autoImplicit false

namespace TaylorSimulationCompletionRegression

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing
open Qatlib.Concepts.RiskEstimation.PopulationGap
open Matrix
open scoped BigOperators

/-! ## A concrete time-dependent instance -/

/-- The demo Hamiltonian's real, time-dependent term coefficients: the first
term is constant, the second one grows with the evolution time. -/
def demoCoeff : ℝ → Fin 2 → ℝ
  | _, 0 => 1
  | t, 1 => t

/-- The demo Hamiltonian's two unitaries: the Pauli `Z` and `X` matrices. -/
def demoPauli : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => fun i j => if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else 0)
  | 1 => fun i j => if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 0 else -1)

/-- The demo's grid: three rational grid nodes. -/
def demoM : ℕ := 3

/-- The demo's word order. -/
def demoK : ℕ := 2

/-- The demo's initial address: the first grid node and the first term. -/
def demoJ0 : Fin 3 × Fin 2 := (⟨0, by norm_num⟩, 0)

/-! ## The explicit rational finite time grid -/

/-- The rational grid point `τ·j/M` of the source's left-endpoint grid is the
explicit rational `1/6` at `j = 1` of a `3`-node grid with `τ = 1/2`. -/
example : ratGridTime (1 / 2 : ℚ) 3 ⟨1, by norm_num⟩ = 1 / 6 := by
  norm_num [ratGridTime]

/-- The rational grid point transports to the real grid point of the source. -/
example : (ratGridTime (1 / 2 : ℚ) 3 ⟨1, by norm_num⟩ : ℝ) =
    gridTime (1 / 2 : ℝ) 3 ⟨1, by norm_num⟩ := by
  norm_num [ratGridTime, gridTime]

/-- The grid is strictly increasing for a positive step, so the three grid
nodes are three distinct times. -/
example : gridTime (1 / 2 : ℝ) 3 ⟨0, by norm_num⟩ < gridTime (1 / 2 : ℝ) 3 ⟨1, by norm_num⟩ := by
  norm_num [gridTime]

/-! ## The repeated-time bookkeeping -/

/-- A concrete time tuple: two slots at the first grid node and one at the
second.  The count vector records the repeated node. -/
example : (fun j : Fin 3 => timeCount (fun a : Fin 3 => [0, 0, 1][a.val]) j) =
    (fun j : Fin 3 => if j = 0 then 2 else if j = 1 then 1 else 0) := by
  decide

/-- The canonical arrangement of that count vector keeps the repeated node
adjacent: two copies of the first grid node and one of the second. -/
example : canonTimes (fun j : Fin 3 => if j = 0 then 2 else if j = 1 then 1 else 0) =
    [0, 0, 1] := by
  decide

/-- The canonical arrangement realises its count vector: it has one slot per
counted node, so this arrangement of a count vector summing to three has three
slots. -/
example : (canonTimes (fun j : Fin 3 => if j = 0 then 2 else if j = 1 then 1 else 0)).length = 3 := by
  rw [canonTimes_length]
  decide

/-- The canonical arrangement carries `c j` copies of the grid node `j`: the
count vector is realised by the arrangement, so the repeated node of the source's
cube is kept, not lost. -/
example : Multiset.count 1 ((canonTimes (fun j : Fin 3 => if j = 0 then 2 else if j = 1 then 1 else 0)
    : List (Fin 3)) : Multiset (Fin 3)) = 1 := by
  rw [canonTimes_count]
  decide

/-- The count vector of a tuple sums to the tuple length: no node is lost. -/
example : (∑ j : Fin 3, timeCount (fun a : Fin 3 => [0, 0, 1][a.val]) j) = 3 := by
  decide

/-- The demo's canonical two-slot word: both slots sit at the first grid node. -/
def demoWordCanonical : TimeWordLabel (Fin 2) demoK demoM :=
  Sum.inl ⟨⟨2, by norm_num [demoK]⟩, fun a : Fin 2 => ((0 : Fin 3), a)⟩

/-- The demo's non-canonical two-slot word: the grid indices decrease, so the
letters are not in the source's time order. -/
def demoWordUnsorted : TimeWordLabel (Fin 2) demoK demoM :=
  Sum.inl ⟨⟨2, by norm_num [demoK]⟩,
    fun a : Fin 2 => if a = 0 then ((1 : Fin 3), 0) else ((0 : Fin 3), 0)⟩

/-- The letters of the canonical two-slot word. -/
def demoLettersCanonical : Fin 2 → (Fin 3 × Fin 2) := fun a => ((0 : Fin 3), a)

/-- The demo's time tuple with a repeated node: two slots at the first grid
node and one at the second. -/
def demoTuple : Fin 3 → Fin 3 := fun a => if a = 0 then 0 else if a = 1 then 0 else 1

/-- The demo's grid mass: the `l1` mass of the Hamiltonian at each grid node. -/
def demoMass : Fin 3 → ℝ := fun j => (j.val + 1 : ℝ)

/-- **The repeated-time counting** of the source's Eq. (28) cube: the count
vector of a time tuple determines the multiset product, so the repeated nodes
are counted and not lost. -/
example : (∏ a : Fin 3, demoMass (demoTuple a)) =
    ∏ j : Fin 3, (demoMass j) ^ (timeCount demoTuple j) := by
  exact timeCount_prod (M := 3) demoMass demoTuple

/-- The companion product-of-sums identity: the sum over the time tuples of the
multiset product is the `l`-th power of the grid mass. -/
example : (∑ t : Fin 3 → Fin 3, ∏ a, |demoMass (t a)|) = (∑ j : Fin 3, |demoMass j|) ^ 3 := by
  exact time_sum_prod_abs (M := 3) demoMass 3

/-! ## The actual coefficient and angle blocks -/

/-- The two-slot word at the first grid node is time-canonical: its grid indices
are the canonical arrangement of its own count vector. -/
example : timeCanonical (fun a : Fin 2 => ((0 : Fin 3), a)) := by
  unfold timeCanonical
  decide

/-- The two-slot word with decreasing grid indices is *not* time-canonical: the
program may not apply its letters out of the source's time order. -/
example : ¬ timeCanonical (fun a : Fin 2 => if a = 0 then ((1 : Fin 3), 0) else (0, 0)) := by
  unfold timeCanonical
  decide

/-- The failure branch: a word that is not time-canonical carries no
coefficient at all. -/
example : timeCoeff demoCoeff (1 / 2 : ℝ) demoM demoK demoWordUnsorted = 0 := by
  exact timeCoeff_noncanonical demoCoeff (1 / 2 : ℝ) demoM demoK
    (by unfold timeCanonical; decide)

/-- The successful branch: a time-canonical word carries the source's Eq. (28)
coefficient — the grid weight, the term coefficients and the repeated-time
multiplicity. -/
example : timeCoeff demoCoeff (1 / 2 : ℝ) demoM demoK demoWordCanonical =
      (taylorWordCoefficient (K := demoK) (timeScale demoCoeff (1 / 2 : ℝ) demoM) (1 / 2 : ℝ)
        ⟨⟨2, by norm_num [demoK]⟩, demoLettersCanonical⟩) *
        ((timeMultiplicity 2 demoM (wordTimeCount demoLettersCanonical) : ℝ)) := by
  exact timeCoeff_canonical demoCoeff (1 / 2 : ℝ) demoM demoK
    (by unfold timeCanonical; decide)

/-- The grid weight of the source's Eq. (28) is visible in the coefficient:
every term coefficient carries the `1/M` factor of the discretized cube. -/
example : (timeScale demoCoeff (1 / 2 : ℝ) demoM (⟨1, by norm_num [demoM]⟩, 0) : ℂ) =
    ((demoCoeff (gridTime (1 / 2 : ℝ) 3 ⟨1, by norm_num⟩) 0 : ℂ) / (3 : ℂ)) := by
  simp [timeScale, demoCoeff, demoM]

/-- The two padding labels of the scale-two balancing cancel each other. -/
example : timeCoeff demoCoeff (1 / 2 : ℝ) demoM demoK (Sum.inr false) +
      timeCoeff demoCoeff (1 / 2 : ℝ) demoM demoK (Sum.inr true) = 0 := by
  exact timeCoeff_padding_sum demoCoeff (1 / 2 : ℝ) demoM demoK

/-- The averaged grid mass of the source's coefficient family: the `1/M` grid
weight is carried by every term coefficient. -/
example : taylorLambda (timeScale demoCoeff (1 / 2 : ℝ) demoM) * (demoM : ℝ) =
    ∑ j : Fin 3, ∑ m : Fin 2, |demoCoeff (gridTime (1 / 2 : ℝ) 3 j) m| := by
  exact timeScale_lambda demoCoeff (1 / 2 : ℝ) demoM (by norm_num [demoM])

/-- The angle block of the program is a genuine unitary. -/
example : timePhaseGate demoCoeff (1 / 2 : ℝ) demoM demoK ∈
    Matrix.unitaryGroup (TimeWordLabel (Fin 2) demoK demoM) ℂ := by
  exact timePhaseGate_unitary demoCoeff (1 / 2 : ℝ) demoM demoK

/-! ## The syntactic ledger of a concrete proposed program word -/

/-- The syntactic ledger of the concrete word: two controlled-SELECT labels
(one per word position) and seven known-matrix macros (four routing macros, the
coefficient phase diagonal and the two PREPARE reflections). -/
example : adjointQueryCount (timeLCUWord demoCoeff demoPauli demoM demoJ0 (1 / 2 : ℝ)
      demoK) = demoK ∧
    adjointGateCount (timeLCUWord demoCoeff demoPauli demoM demoJ0 (1 / 2 : ℝ)
      demoK) = 2 * demoK + 3 := by
  exact timeLCUWord_counts demoCoeff demoPauli demoM demoJ0 (1 / 2 : ℝ) demoK

/-- The syntactic ledger of the inverse word. -/
example : adjointQueryCount (adjointCircuit
      (timeLCUWord demoCoeff demoPauli demoM demoJ0 (1 / 2 : ℝ) demoK)) = demoK ∧
    adjointGateCount (adjointCircuit
      (timeLCUWord demoCoeff demoPauli demoM demoJ0 (1 / 2 : ℝ) demoK)) = 2 * demoK + 3 := by
  exact timeLCUWord_inverse_counts demoCoeff demoPauli demoM demoJ0 (1 / 2 : ℝ) demoK

/-! ## The source's effective grid -/

/-- The source's effective grid makes the Eq. (28) grid budget at most `ε`: for
`Λ = L = τ = 1` and `ε = 1/2` the grid `effectiveTimeGrid 1 1 1 (1/2) = 7` gives
the budget `3/7 ≤ 1/2`. -/
example : effectiveTimeGrid 1 1 1 (1 / 2 : ℝ) = 7 ∧
    (2 * 1 ^ 2 + 1) * 1 ^ 2 / (effectiveTimeGrid 1 1 1 (1 / 2 : ℝ) : ℝ) ≤ 1 / 2 := by
  constructor
  · norm_num [effectiveTimeGrid]
  · exact effectiveTimeGrid_budget 1 1 1 (1 / 2 : ℝ) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- The effective grid is a positive number of nodes. -/
example : 0 < effectiveTimeGrid 1 1 1 (1 / 2 : ℝ) := by
  exact effectiveTimeGrid_pos 1 1 1 (1 / 2 : ℝ) (by norm_num)

/-! ## The built endpoint -/

/-- A retained helper of the construction, consumed:
the canonical branch of the source's Eq. (28) coefficient. -/
theorem demo_complete_canonical :
    ∀ (h : ℝ → Fin 2 → ℝ) (τ : ℝ) (M K : ℕ) {l : Fin (K + 1)}
      {letters : Fin l.val → (Fin M × Fin 2)}, timeCanonical letters →
        timeCoeff h τ M K (Sum.inl ⟨l, letters⟩) =
          taylorWordCoefficient (timeScale h τ M) τ ⟨l, letters⟩ *
            ((timeMultiplicity l.val M (wordTimeCount letters) : ℝ)) := by
  exact (clause45_complete (J := Fin 2) (I := Fin 2)).1

/-- Another retained helper of the construction, consumed:
the source's effective grid budget. -/
theorem demo_complete_effective_grid :
    ∀ (Λ L τ ε : ℝ), 0 < ε → 0 ≤ Λ → 0 ≤ L → 0 ≤ τ →
      (2 * Λ ^ 2 + L) * τ ^ 2 / (effectiveTimeGrid Λ L τ ε : ℝ) ≤ ε := by
  exact (clause45_complete (J := Fin 2) (I := Fin 2)).2.2.2.2.2.2.2

end TaylorSimulationCompletionRegression

end QatlibTests.TaylorSimulationCompletionCoreRegression
