/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionStability

@[expose] public section

/-!
# Total error of the scheduled physical circuit

Every one of the `m n` locations pays for both its ancillary state and its
local unitary. The comparison is in the original induced Schatten norm.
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
open Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianEvolutionDeriv

variable {D m : ℕ}

/-- Ordered accumulation for arbitrary implementations on fresh registers. -/
theorem word_gap {δ : ℝ} (f g : Fin m → Operator D → Operator D)
    (h : ∀ i (X Y : Operator D), X.traceNorm ≤ 1 → (f i X).traceNorm ≤ 1 ∧
      (f i X - g i Y).traceNorm ≤ δ + (X - Y).traceNorm)
    (X Y : Operator D) (hx : X.traceNorm ≤ 1) :
    (Collision.run f X - Collision.run g Y).traceNorm ≤ m * δ + (X - Y).traceNorm := by
  induction m generalizing X Y with
  | zero => simp [Collision.run]
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := h 0 X Y hx
    have hu := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ) _ (g 0 Y) h₁
    unfold Collision.run at *
    simp only [List.ofFn_succ, List.foldl_cons, Nat.cast_succ]
    exact hu.trans (by linarith)

theorem pass_gap {U V : Fin m → Joint D}
    (hu : ∀ i, U i ∈ Matrix.unitaryGroup _ ℂ) (hv : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    {p q : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    {δ : ℝ} (hδ : ∀ i, 2 * |p i-q i| + 2 * ‖U i-V i‖ ≤ δ)
    {X : Operator D} (hx : X.traceNorm ≤ 1) :
    (Collision.run (fun i => riStepMap (U i) (Thermal.state (p i))) X -
      Collision.run (fun i => riStepMap (V i) (Thermal.state (q i))) X).traceNorm ≤ m * δ := by
  suffices h : ∀ i (Y Z : Operator D), Y.traceNorm ≤ 1 →
      (riStepMap (U i) (Thermal.state (p i)) Y).traceNorm ≤ 1 ∧
      (riStepMap (U i) (Thermal.state (p i)) Y -
        riStepMap (V i) (Thermal.state (q i)) Z).traceNorm ≤ δ + (Y-Z).traceNorm by
    simpa only [sub_self, Matrix.traceNorm_zero, add_zero] using
      word_gap (fun i => riStepMap (U i) (Thermal.state (p i)))
        (fun i => riStepMap (V i) (Thermal.state (q i))) h X X hx
  intro i Y Z hy
  refine ⟨(Collision.map_le ⟨_,hu i⟩ (Thermal.state_density (hp i).1 (hp i).2) Y).trans hy,?_⟩
  rw [← sub_add_sub_cancel _ (riStepMap (V i) (Thermal.state (q i)) Y) _,
    map_difference (V i)]
  refine (Matrix.traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (step_error (p := p i) (hu i) (hv i) (hq i) Y).trans
      ((mul_le_of_le_one_right (by positivity) hy).trans (hδ i))
  · exact Collision.map_le ⟨_,hv i⟩ (Thermal.state_density (hq i).1 (hq i).2) _

/-- The executed product followed by a single discard, using all `m n` bath qubits. -/
def output (V : Fin m → Joint D) (B : Fin m → Operator 2) (n : ℕ) (X : Operator D) :=
  (program V n * (X ⊗ₖ supply B n) * (program V n)ᴴ).traceRight

/-- The same bound applies to deferred discard and, by `reduced_program`, fresh-qubit reuse. -/
theorem accuracy (G : GKSL D) {M V : Fin m → Joint D} (hh : ∀ i, (M i).IsHermitian)
    (hv : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ) {p q : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) {δ : ℝ}
    (hδ : ∀ i, 2 * |p i-q i| + 2 * ‖NormedSpace.exp (Collision.exponent (M i) (t/n)) - V i‖ ≤ δ) :
    inducedOneNorm (fun X => lindbladSemigroup G t X -
      output V (fun i => Thermal.state (q i)) n X) ≤
      correspondenceError G M (fun i => Thermal.state (p i)) t n + (m*n : ℕ) * δ := by
  let U := fun i => NormedSpace.exp (Collision.exponent (M i) (t/n))
  let B := fun i => Thermal.state (p i)
  have hu (i) : U i ∈ Matrix.unitaryGroup _ ℂ := by
    rw [show U i = NormedSpace.exp (Collision.exponent (M i) (t/n)) from rfl,
      Collision.exponent, ← neg_mul]
    exact hermitian_exp_mem_unitaryGroup _ (hh i) _
  refine Collision.induced_le ?_
  intro X hx
  have hc := Collision.test_le G hh (B := B)
    (fun i => Thermal.state_density (hp i).1 (hp i).2) ht n hx
  let j := (order m n).get
  have he := pass_gap (U := repeated U n) (V := repeated V n)
    (p := repeated p n) (q := repeated q n) (δ := δ)
    (fun i => hu (j i)) (fun i => hv (j i)) (fun i => hp (j i)) (fun i => hq (j i))
    (fun i => hδ (j i)) hx
  conv_rhs at he => rw [length_order]
  have hd : (riComposite M B t n X - output V (fun i => Thermal.state (q i)) n X).traceNorm ≤
      (m*n : ℕ) * δ := by
    unfold output
    rw [reduced_program]
    change (((Collision.run (fun i => riStepMap (U i) (B i)))^[n]) X - _).traceNorm ≤ _
    rw [← repeat_run, ← repeat_run]
    exact he
  rw [← sub_add_sub_cancel _ (riComposite M B t n X) _]
  exact (Matrix.traceNorm_add_le _ _).trans (add_le_add hc hd)

end Qatlib.Papers.RepeatedLind23.MainResults.Execution
