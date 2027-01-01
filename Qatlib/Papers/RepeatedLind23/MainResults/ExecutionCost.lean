/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ExecutionError
public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalBudget

@[expose] public section

/-!
# Per-location tolerances and actual charges for the full schedule

Half the budget goes to the collision approximation. Each of the two
implementation errors receives one quarter, divided by all `m n` uses.
Counting the binary rotations and CNOTs includes every fresh preparation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Execution

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Deferred
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)

variable {D m : ℕ}

/-- Read a tariff at every actual label of the executed sequence. -/
def charge (n : ℕ) (c : Fin m → ℕ) := ((order m n).map c).sum

theorem charge_eq (n : ℕ) (c : Fin m → ℕ) : charge n c = n * ∑ i, c i := by
  simp [charge,order,List.map_flatten,List.map_replicate,List.map_ofFn,
    List.sum_flatten,List.sum_ofFn]

theorem charge_le (n : ℕ) (c : Fin m → ℕ) {k : ℕ} (h : ∀ i, c i ≤ k) :
    charge n c ≤ m * n * k := by
  rw [charge_eq, Nat.mul_comm m n, Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- Allowed trace error for each preparation. The operator error for the
interaction unitary receives half of this tolerance. -/
def tolerance (m n : ℕ) (ε : ℝ) := ε / (4 * (m*n : ℕ))

theorem tolerance_pos {n : ℕ} {ε : ℝ} (hm : 0 < m) (hn : 0 < n) (he : 0 < ε) :
    0 < tolerance m n ε := by unfold tolerance; positivity

/-- The same concrete preparation words witness fidelity, resource count
and support for the actual full-register circuit. -/
def Executes (G : GKSL D) (V : Fin m → Joint D) (p : Fin m → ℝ)
    (n : ℕ) (t ε : ℝ) : Prop :=
  ∃ w : Fin m → List ℕ,
    (∀ i, 2 * |p i - Preparation.probability (w i)| ≤ tolerance m n ε) ∧
    (∀ i j, j ∈ w i → 1 ≤ j ∧ j ≤ Preparation.precision (tolerance m n ε)) ∧
    charge n (fun i => (w i).length + 1) ≤ m * n * (Preparation.precision (tolerance m n ε) + 1) ∧
    program V n ∈ Matrix.unitaryGroup (Space D (order m n).length) ℂ ∧
    inducedOneNorm (fun X => lindbladSemigroup G t X -
      output V (fun i => Preparation.prepared (w i)) n X) ≤ ε

theorem implement (G : GKSL D) (hm : 0 < m) {n : ℕ} (hn : 0 < n)
    {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) {M V : Fin m → Joint D}
    (hh : ∀ i, (M i).IsHermitian) (hv : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hc : correspondenceError G M (fun i => Thermal.state (p i)) t n ≤ ε/2)
    (hu : ∀ i, ‖NormedSpace.exp (Collision.exponent (M i) (t/n)) - V i‖ ≤ tolerance m n ε / 2) :
    Executes G V p n t ε := by
  have hz := tolerance_pos hm hn he
  choose w hl hb hp' _ using fun i => Preparation.synthesize (hp i).1 (hp i).2 hz
  refine ⟨w,hp',hb,charge_le _ _ hl,?_,?_⟩
  · exact circuit_unitary (U := repeated V n) (fun i => hv ((order m n).get i))
  · simp only [Preparation.prepared_eq]
    have ha := accuracy G hh hv hp (fun i => Preparation.probability_range (w i)) ht n
      (δ := 2 * tolerance m n ε) (fun i => by linarith [hp' i, hu i])
    refine ha.trans ((add_le_add_left hc _).trans ?_)
    unfold tolerance
    exact le_of_eq (by field_simp; ring)

end Qatlib.Papers.RepeatedLind23.MainResults.Execution
