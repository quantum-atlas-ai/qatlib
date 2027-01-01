/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.MeasuredCost

@[expose] public section

/-!
# Reference-phase costs in the unfolded DB-QITE word

The phase subroutine and the recursive preparation are different
objects in arXiv:2504.01065v1, Equations (11)–(12) and Section 3.1.
The two local circuits share a gate list up to and including their
only angle-dependent gate. The measured decoder uses no angle.
The total below sums the entangling costs over the actual signed
word, with externally supplied charges for preparation and simulation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.ReflectionCost

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Papers.GroundDBrak24.MainResults.FoldedQueries
open Qatlib.Papers.RiemannQITE25.MainResults.Conjunction
open Qatlib.Papers.RiemannQITE25.MainResults.ReferencePhase
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredPhase
open Qatlib.Papers.RiemannQITE25.MainResults.Word

/-- Both programs use one variable gate. All the other gates in their
shared prefix and in the coherent suffix are fixed across all angles.
The distinguished gate takes different values at zero and at pi. -/
theorem single_angle (n : ℕ) (hn : 2 ≤ n) :
    Rz 0 ≠ Rz Real.pi ∧
    ∃ before after : List (ReflectionGate (n + (n - 1))), ∀ r : ℝ,
      prefixProgram n hn r = before ++ [.inl (lastFlag n hn, Rz r)] ∧
      phaseProgram n hn r = prefixProgram n hn r ++ after := by
  constructor
  · intro h
    have he := congrArg (fun A : Matrix Bool Bool ℂ => A true true) h
    norm_num [Rz, Complex.exp_pi_mul_I] at he
  · refine ⟨reflectionDataFlips n ++ ladder n (n - 1),
      reflectionAdjoint (ladder n (n - 1)) ++ reflectionDataFlips n, fun r => ⟨rfl, ?_⟩⟩
    simp only [phaseProgram, prefixProgram, List.append_assoc]

/-- A circuit family must realize the pulse on every data input, restore
all work wires, use legal gates, and pay the specified number of CNOTs. -/
def realizes (n k : ℕ) (program : ℝ → List (ReflectionGate (n + (n - 1)))) : Prop :=
  ∀ r, reflectionLegal (program r) ∧ cnots (program r) = k ∧
    ∀ ψ, Run 1 (reflectionCompile (program r)) (reflectionEmbed n ψ) =
      reflectionEmbed n (ApplyGate (referenceMatrix n r) ψ)

/-- The exact coherent claim holds for the explicit list at every angle. -/
theorem realizes_phase (n : ℕ) (hn : 2 ≤ n) :
    realizes n (6 * n - 6) (phaseProgram n hn) :=
  fun r => ⟨(phase_program_cost n hn r).1, (phase_program_cost n hn r).2.1,
    phase_program_run n hn r⟩

/-- Each diagonal occurrence pays for the local implementation at its own
signed angle. The warm start and Hamiltonian query each have a fixed charge. -/
def localCharge (n : ℕ) (hn : 2 ≤ n) (warm simulation : ℕ) : Gate ℝ → ℕ
  | .warm _ => warm
  | .hamiltonian _ => simulation
  | .diagonal r => cnots (phaseProgram n hn r)

/-- The local gate count factors through the three query counts. -/
theorem sum_charges (n : ℕ) (hn : 2 ≤ n) (a b : ℕ) (w : List (Gate ℝ)) :
    (w.map (localCharge n hn a b)).sum = charge a b (6 * n - 6) w := by
  induction w with
  | nil => simp [charge, count]
  | cons g gs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have hc (r : ℝ) := (realizes_phase n hn r).2.1
    cases g <;> simp [charge, localCharge, count, Gate.kind, hc,
      Nat.add_mul] <;> omega

/-- Total CNOTs before optional pulse fusion. Even at depth zero the
initial preparation is charged once. -/
theorem total_entangling (n : ℕ) (hn : 2 ≤ n) (a b : ℕ) (s : ℕ → ℝ) (k : ℕ) :
    2 * ((prepareWord gcStep s k).map (localCharge n hn a b)).sum + (2 * b + (6 * n - 6)) =
      3 ^ k * (2 * a + 2 * b + (6 * n - 6)) := by
  rw [sum_charges]
  exact gc_word_charge s k a b _

end Qatlib.Papers.RiemannQITE25.MainResults.ReflectionCost
