/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SourceModel
import QuantumInfo.Channels.CPTP
public import Qatlib.Concepts.Information.Channels.RawChannelWord.CptpWordBound.RawChannelWord
public import Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianEvolutionDeriv

@[expose] public section

/-!
# Trace-norm control of the actual repeated-interaction map

Eq. (16) uses a supremum over the entire trace-norm unit ball, including
non-Hermitian matrix units. The contractions below hold for that ball.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Collision

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianEvolutionDeriv

variable {D E m : ℕ}

theorem discard_le (X : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ) :
    X.traceRight.traceNorm ≤ X.traceNorm := by
  let C : CPTPMap (Fin D × Fin E) (Fin D) := CPTPMap.traceRight
  exact cp_tp_raw_contraction C.map C.cp C.TP X

theorem append_le {B : Operator E} (hB : IsDensityOperator B) (X : Operator D) :
    (X ⊗ₖ B).traceNorm ≤ X.traceNorm := by
  let T : MatrixMap (Fin D) (Fin D × Fin E) ℂ := {
    toFun := fun A => A ⊗ₖ B
    map_add' := by intros; rw [Matrix.add_kronecker]
    map_smul' := by intros; rw [Matrix.smul_kronecker, RingHom.id_apply] }
  have ht : T.IsTracePreserving := by
    intro Y
    change (Y ⊗ₖ B).trace = Y.trace
    rw [Matrix.trace_kronecker, hB.2, mul_one]
  exact cp_tp_raw_contraction T (MatrixMap.kron_kronecker_const hB.1) ht X

theorem flow_le (G : GKSL D) {t : ℝ} (ht : 0 ≤ t) (X : Operator D) :
    (lindbladSemigroup G t X).traceNorm ≤ X.traceNorm :=
  cp_tp_raw_contraction (lindbladSemigroupMap G t ht) (lindbladSemigroupMap_cp G t ht)
    (trace_lindbladSemigroup G t) X

theorem map_le (U : Matrix.unitaryGroup (Fin D × Fin E) ℂ)
    {B : Operator E} (hB : IsDensityOperator B) (X : Operator D) :
    (riStepMap U.val B X).traceNorm ≤ X.traceNorm := by
  unfold riStepMap
  refine (discard_le _).trans ?_
  let C := CPTPMap.ofUnitary U
  exact (cp_tp_raw_contraction C.map C.cp C.TP (X ⊗ₖ B)).trans (append_le hB X)

theorem step_le {H : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ} (hH : H.IsHermitian)
    {B : Operator E} (hB : IsDensityOperator B) (τ : ℝ) (X : Operator D) :
    (riStepFromHamiltonian H B τ X).traceNorm ≤ X.traceNorm := by
  let U : Matrix.unitaryGroup (Fin D × Fin E) ℂ :=
    ⟨_, hermitian_exp_mem_unitaryGroup H hH τ⟩
  unfold riStepFromHamiltonian
  rw [← neg_mul]
  exact map_le U hB X

theorem pass_le {H : Fin m → Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ}
    (hH : ∀ i, (H i).IsHermitian) {B : Fin m → Operator E}
    (hB : ∀ i, IsDensityOperator (B i)) (τ : ℝ) (X : Operator D) :
    (riPass H B τ X).traceNorm ≤ X.traceNorm := by
  suffices h : ∀ (l : List (Operator D → Operator D)), (∀ f ∈ l, ∀ Y,
      (f Y).traceNorm ≤ Y.traceNorm) → ∀ Y : Operator D,
      (l.foldl (fun ρ (f : Operator D → Operator D) => f ρ) Y).traceNorm ≤ Y.traceNorm by
    unfold riPass
    apply h
    simp only [List.mem_ofFn]
    rintro f ⟨i, rfl⟩
    exact step_le (hH i) (hB i) τ
  intro l
  induction l with
  | nil => simp
  | cons f l ih =>
    intro h Y
    rw [List.foldl_cons]
    exact (ih (fun g hg => h _ (List.mem_cons_of_mem _ hg)) (f Y)).trans
      (h f (List.mem_cons_self ..) Y)

theorem composite_le {H : Fin m → Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ}
    (hH : ∀ i, (H i).IsHermitian) {B : Fin m → Operator E}
    (hB : ∀ i, IsDensityOperator (B i)) (t : ℝ) (n : ℕ) (X : Operator D) :
    (riComposite H B t n X).traceNorm ≤ X.traceNorm := by
  unfold riComposite
  generalize t / (n : ℝ) = τ
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (pass_le hH hB τ _).trans ih

/-- Any admissible test operator certifies a lower bound on Eq. (16). -/
theorem test_le (G : GKSL D) {H : Fin m → Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ}
    (hH : ∀ i, (H i).IsHermitian) {B : Fin m → Operator E}
    (hB : ∀ i, IsDensityOperator (B i)) {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    {X : Operator D} (hX : X.traceNorm ≤ 1) :
    (lindbladSemigroup G t X - riComposite H B t n X).traceNorm ≤
      correspondenceError G H B t n := by
  unfold correspondenceError inducedOneNorm
  refine le_csSup ?_ ⟨X,hX,rfl⟩
  refine ⟨2, ?_⟩
  rintro _ ⟨Y,hY,rfl⟩
  change (lindbladSemigroup G t Y - riComposite H B t n Y).traceNorm ≤ 2
  rw [sub_eq_add_neg]
  refine (Matrix.traceNorm_add_le _ _).trans ?_
  rw [Matrix.traceNorm_neg]
  linarith [flow_le G ht Y, composite_le hH hB t n Y]

end Qatlib.Papers.RepeatedLind23.MainResults.Collision
