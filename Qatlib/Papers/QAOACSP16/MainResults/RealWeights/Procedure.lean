/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Comparison

@[expose] public section

/-!
# Actual finite-data program and arithmetic selector

Given the integer weight codes, the algorithm draws fresh bits,
constructs the grid phase circuit from the resulting indices and
selects an observed assignment using the integer-pair tournament.
The input probability space is absent from the procedure.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Terms

open Grid Quadratic Complexity
open MeasureTheory Readout
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type} {m N K k D r : ℕ} {B v : ℝ} (A : Terms V m)

/-- A deterministic circuit description on the given grid alphabet.
The dummy law supplies only the record type of the gate compiler. -/
private def executable (B : ℝ) (N : ℕ) : Drive V (Fin (N+1)) m where
  support := A.support
  active := A.active
  amplitude i j := A.scale i * weight B j
  law _ := {
    prob j := if j = 0 then 1 else 0
    nonneg j := by split <;> simp
    sum_one := by simp }

/-- Output assignment of the procedure after obtaining the indicated
measurement record. -/
def result (p : Pattern m) (K : ℕ) (hr : 0 < r)
    (z : Fin m → Fin (N+1)) (y : Fin r → V → Bool) :=
  y (select p K A.support hr z y)

variable [Fintype V] [DecidableEq V]

/-- One elementary circuit, determined entirely by the rounded data. -/
def word (k D : ℕ) (B v : ℝ) (z : Fin m → Fin (N+1)) :=
  Gates.prepare Finset.univ.toList ++
    ((List.finRange m).flatMap (fun i => Gates.listed (A.scale i * weight B (z i))
      (Budget.angle k D B v) (A.support i).toList) ++
      Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.mixerWord (Estimate.angle k) Finset.univ)

/-- The same word is obtained for every population of real weights. -/
theorem word_eq (hB : 0 < B) (hN : 0 < N) (M : Fin m → Measure (Input B))
    [∀ i, IsProbabilityMeasure (M i)] (k D : ℕ) (v : ℝ) (z : Fin m → Fin (N+1)) :
    A.word k D B v z =
      Gates.program (A.drive hB hN M) z (Estimate.angle k) (Budget.angle k D B v) := rfl

/-- The quantum execution requires at most the specified linear
number of elementary gates and realizes the measured distribution. -/
theorem word_spec (hw : ∀ i, (A.support i).card ≤ k)
    (D : ℕ) (B v : ℝ) (z : Fin m → Fin (N+1)) :
    IsUnitaryCircuit (A.word k D B v z) ∧ QueryCount (A.word k D B v z) = 0 ∧
      GateCount (A.word k D B v z) ≤ 2*Fintype.card V + m*(2*k-1) ∧
      ∀ x, ‖Run 1 (A.word k D B v z) (Gates.zero V) x‖^2 =
        (A.circuit k D B v z).prob x := by
  have h := Gates.resources (A.executable B N) z (Estimate.angle k) (Budget.angle k D B v) hw
  exact ⟨h.1,h.2.1,h.2.2.1,Gates.measured (A.executable B N) z
    (Estimate.angle k) (Budget.angle k D B v)⟩

/-- The inner success probability of the finite executable procedure. -/
def conditional (p : Pattern m) (K k D : ℕ) (B v : ℝ) (w : Fin m → Input B)
    (q : Fin m → Code (Budget.cells k D B v) (bits m (Budget.cells k D B v))) :=
  let N := Budget.cells k D B v
  (coins m (bits m N)).expect fun s =>
    let z := draw q s
    (A.circuit k D B v z).probEvent fun y =>
      Budget.margin k D m B v ≤ A.value (fun i => (w i).val)
        (A.result p K (Budget.shots_pos k D B v) z y)

/-- General guarantee for the finite input and integer comparison model. -/
theorem guaranteed (p : Pattern m) (hp : describes p K A)
    (hB : 0 < B) (M : Fin m → Measure (Input B)) [∀ i, IsProbabilityMeasure (M i)]
    (hc : ∀ i, ∫ x, x.val ∂M i = 0) (hw : ∀ i, (A.support i).card ≤ k)
    (hd : ∀ j, (Finset.univ.filter fun i => j ∈ A.support i).card ≤ D)
    (hm : 0 < m) (hk : 0 < k) (hD : 0 < D) (hv : 0 < v) (hvar : v*m ≤ A.mass M) :
    let N := Budget.cells k D B v
    let b := bits m N
    ∃ G : Set (Fin m → Input B), MeasurableSet G ∧
      1 - Budget.loss k D m B v ≤ (Measure.pi M).real G ∧
      ∀ w ∈ G, ∀ q : Fin m → Code N b, (∀ i, accurate (q i) (w i)) →
        3/4 ≤ A.conditional p K k D B v w q :=
  A.real_inputs hB M hc hw hd hm hk hD hv hvar (select p K A.support (Budget.shots_pos _ _ _ _))
    (Quadratic.maximal p K (Budget.shots_pos _ _ _ _) hp hB (Budget.cells_pos _ _ _ _))

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Terms
