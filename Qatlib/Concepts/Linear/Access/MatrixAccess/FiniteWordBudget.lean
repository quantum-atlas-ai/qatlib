/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.FiniteGateDescription
public import Qatlib.Concepts.Linear.Access.MatrixAccess.LifoAllocator
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.FiniteReferenceTraceError

/-!
# Error and gate budgets for fixed-alphabet substitutions

A segment is a list of addressed gates from the fixed H, X, T, inverse T, and
CNOT alphabet. Replacing each ideal unitary by a legal segment accumulates
its actual operator error once and counts every emitted gate. The theorem
also transports the bound to trace norm for an arbitrary finite reference.
The segment producer supplies the local approximation guarantees.
-/

@[expose] public section

namespace Qatlib.Concepts.MatrixAccess.MatrixBackend

open Matrix
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.ReferenceError.RefTraceError
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

/-- The matrix of a fixed-alphabet segment, with its first instruction acting first. -/
def segmentMatrix (w : ℕ) (word : List FiniteGateCode) : Matrix (Reg w) (Reg w) ℂ :=
  (word.reverse.map (finiteCodeMatrix w)).prod

/-- A legal addressed segment realizes a unitary matrix. -/
theorem segment_matrix_unitary (w : ℕ) (word : List FiniteGateCode)
    (h : finiteWordLegal w word = true) :
    segmentMatrix w word ∈ Matrix.unitaryGroup (Reg w) ℂ := by
  have aux : ∀ gs : List FiniteGateCode, (∀ g ∈ gs, finiteCodeLegal w g = true) →
      (gs.map (finiteCodeMatrix w)).prod ∈ Matrix.unitaryGroup (Reg w) ℂ := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
      intro hg
      exact Submonoid.mul_mem _ (finiteCodeMatrix_unitary _ _ (hg g (by simp)))
        (ih (fun x hx => hg x (by simp [hx])))
  exact aux _ fun g hg => (List.all_eq_true.mp h) _ (List.mem_reverse.mp hg)

/-- Concatenating emitted segments preserves their execution order. -/
theorem segment_matrix_flatten (w : ℕ) (words : List (List FiniteGateCode)) :
    segmentMatrix w words.flatten = (words.reverse.map (segmentMatrix w)).prod := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    simp only [List.flatten_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← ih]
    simp [segmentMatrix, List.reverse_append, List.prod_append]

/-- The physical segment matrix is the action of the finite-gate circuit on every input. -/
theorem segment_matrix_run (w : ℕ) (word : List FiniteGateCode) (ψ : QState (Reg w)) :
    Run 1 (finiteCodeCircuit w word) ψ = segmentMatrix w word *ᵥ ψ := by
  induction word generalizing ψ with
  | nil => simp [finiteCodeCircuit, segmentMatrix]
  | cons g gs ih =>
    rw [show finiteCodeCircuit w (g :: gs) =
      Step.gate (finiteCodeMatrix w g) :: finiteCodeCircuit w gs from rfl, run_gate, ih]
    simp [segmentMatrix, List.reverse_cons, List.prod_append, ApplyGate, Matrix.mulVec_mulVec]

/-- An ordered replacement by legal finite segments has additive operator
error and an exact gate count on the very same concatenated word. -/
theorem finite_word_substitution {α : Type} (w : ℕ) (schedule : List α)
    (ideal : α → Matrix (Reg w) (Reg w) ℂ) (compile : α → List FiniteGateCode)
    (δ : α → ℝ) (hideal : ∀ a ∈ schedule, ideal a ∈ Matrix.unitaryGroup (Reg w) ℂ)
    (hlegal : ∀ a ∈ schedule, finiteWordLegal w (compile a) = true)
    (herror : ∀ a ∈ schedule, ‖segmentMatrix w (compile a) - ideal a‖ ≤ δ a) :
    let emitted := (schedule.map compile).flatten
    ‖segmentMatrix w emitted - (schedule.reverse.map ideal).prod‖ ≤ (schedule.map δ).sum ∧
    IsUnitaryCircuit (finiteCodeCircuit w emitted) ∧
    QueryCount (finiteCodeCircuit w emitted) = 0 ∧
    GateCount (finiteCodeCircuit w emitted) = (schedule.map fun a => (compile a).length).sum := by
  dsimp only
  have hword : finiteWordLegal w (schedule.map compile).flatten = true := by
    apply List.all_eq_true.mpr
    intro g hg
    obtain ⟨word, hw, hg⟩ := List.mem_flatten.mp hg
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
    exact List.all_eq_true.mp (hlegal a ha) _ hg
  obtain ⟨hunit, hquery, hgate⟩ :=
    (finite_gate_description_rejection_unitarity_and_counts w _).2 hword
  refine ⟨?_, hunit, hquery, ?_⟩
  · rw [segment_matrix_flatten, ← List.map_reverse, List.map_map]
    refine (l2_norm_list_map_prod_sub_prod_le schedule.reverse
      (fun a => segmentMatrix w (compile a)) ideal
      (fun a ha => l2_norm_unitary_le_one (segment_matrix_unitary _ _ (hlegal a (List.mem_reverse.mp ha))))
      (fun a ha => l2_norm_unitary_le_one (hideal a (List.mem_reverse.mp ha)))).trans ?_
    rw [List.map_reverse, List.sum_reverse]
    clear hword hunit hquery hgate hideal hlegal
    induction schedule with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (herror a List.mem_cons_self)
        (ih fun x hx => herror x (List.mem_cons_of_mem _ hx))
  · simpa [List.length_flatten, List.map_map, Function.comp_def] using hgate

/-- Any operator-error budget for two unitary words carries over to their
reference-extended output in trace norm, with factor two on unit-trace-norm inputs. -/
theorem reference_trace_budget {D : ℕ} (actual ideal : Operator D)
    (ha : actual ∈ Matrix.unitaryGroup (Fin D) ℂ) (hi : ideal ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (ε : ℝ) (herr : ‖actual - ideal‖ ≤ ε) :
    ∀ (r : ℕ) (ρ : Matrix (Fin D × Fin r) (Fin D × Fin r) ℂ),
    Matrix.traceNorm (TensorGate actual (1 : Operator r) * ρ * (TensorGate actual (1 : Operator r))ᴴ -
      TensorGate ideal (1 : Operator r) * ρ * (TensorGate ideal (1 : Operator r))ᴴ) ≤
      2 * ε * Matrix.traceNorm ρ := by
  intro r ρ
  exact (finite_reference_conjugation_error actual ideal r ρ ha hi).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Matrix.traceNorm_nonneg ρ))

/-- Approximate intertwiners of a common clean-register embedding compose with
additive error in Euclidean operator norm. This controls the full output,
including the amplitude outside the clean subspace. -/
theorem clean_embedding_substitution {I H : Type} [Fintype I] [Fintype H]
    [DecidableEq I] [DecidableEq H] {α : Type} (order : List α)
    (E : Matrix H I ℂ) (physical : α → Matrix H H ℂ) (logical : α → Matrix I I ℂ)
    (δ : α → ℝ) (hp : ∀ a ∈ order, ‖physical a‖ ≤ 1)
    (hl : ∀ a ∈ order, ‖logical a‖ ≤ 1)
    (he : ∀ a ∈ order, ‖physical a * E - E * logical a‖ ≤ δ a) :
    ‖(order.map physical).prod * E - E * (order.map logical).prod‖ ≤ (order.map δ).sum := by
  induction order with
  | nil => simp
  | cons a rest ih =>
    let P := (rest.map physical).prod
    let L := (rest.map logical).prod
    have hprod : ∀ xs : List α, (∀ b ∈ xs, ‖logical b‖ ≤ 1) →
        ‖(xs.map logical).prod‖ ≤ 1 := by
      intro xs
      induction xs with
      | nil => exact fun _ => l2_norm_one_le (I := I)
      | cons b bs ih' =>
        intro hb
        change ‖logical b * (bs.map logical).prod‖ ≤ 1
        exact (norm_mul_le _ _).trans <|
          (mul_le_mul_of_nonneg_left (ih' fun c hc => hb c (by simp [hc])) (norm_nonneg _)).trans
            (by simpa using hb b (by simp))
    have hL : ‖L‖ ≤ 1 := hprod rest (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    have htail := ih
      (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (fun x hx => he x (List.mem_cons_of_mem _ hx))
    change ‖physical a * P * E - E * (logical a * L)‖ ≤ δ a + (rest.map δ).sum
    have hsplit : physical a * P * E - E * (logical a * L) =
        (physical a * E - E * logical a) * L + physical a * (P * E - E * L) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_mul_of_nonneg_left hL (norm_nonneg _)).trans
          (by simpa using he a List.mem_cons_self))
    · exact (Matrix.l2_opNorm_mul _ _).trans
        ((mul_le_mul_of_nonneg_right (hp a List.mem_cons_self) (norm_nonneg _)).trans
          (by simpa [P, L] using htail))

end

open Qatlib.Concepts.MatrixAccess.MatrixBackend.LifoAllocator

/-- Execute allocation, gates, readout, and release while retaining the exact
peak of the live register. Within an allocation or release, the count changes
monotonically, so operation boundaries suffice to compute this peak. -/
def executeWithPeak : List HCNativeAllocatorOp → HCNativeAllocatorState →
    Option (HCNativeAllocatorState × List HCNativeEvent × ℕ)
  | [], s => some (s, [], s.live.length)
  | op :: ops, s => do
    let (t, events) ← executeAllocatorOp op s
    let (u, tail, peak) ← executeWithPeak ops t
    pure (u, events ++ tail, max s.live.length peak)

/-- A metered run retains the allocator's exact accepted output and events,
and its peak covers both the initial and final live register sizes. -/
theorem execute_with_peak_sound (ops : List HCNativeAllocatorOp)
    (s t : HCNativeAllocatorState) (events : List HCNativeEvent) (peak : ℕ)
    (h : executeWithPeak ops s = some (t, events, peak)) :
    executeAllocatorOps ops s = some (t, events) ∧
      s.live.length ≤ peak ∧ t.live.length ≤ peak := by
  induction ops generalizing s events peak with
  | nil =>
    simp only [executeWithPeak, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [executeAllocatorOps]
  | cons op ops ih =>
    cases hstep : executeAllocatorOp op s with
    | none => simp [executeWithPeak, hstep] at h
    | some step =>
      obtain ⟨u, front⟩ := step
      cases htail : executeWithPeak ops u with
      | none => simp [executeWithPeak, hstep, htail] at h
      | some tail =>
        obtain ⟨v, rest, high⟩ := tail
        simp [executeWithPeak, hstep, htail] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hrun, _, hfinal⟩ := ih _ _ _ htail
        exact ⟨by simp [executeAllocatorOps, hstep, hrun], le_max_left _ _,
          hfinal.trans (le_max_right _ _)⟩

/-- The peak bounds the allocator's live size after every accepted program prefix. -/
theorem execute_with_peak_bounds_prefix (pre post : List HCNativeAllocatorOp)
    (s u t : HCNativeAllocatorState) (front events : List HCNativeEvent) (peak : ℕ)
    (hp : executeAllocatorOps pre s = some (u, front))
    (h : executeWithPeak (pre ++ post) s = some (t, events, peak)) :
    u.live.length ≤ peak := by
  induction pre generalizing s t front events peak with
  | nil =>
    have hs : s = u := by simpa [executeAllocatorOps] using congrArg (Option.map Prod.fst) hp
    exact hs ▸ (execute_with_peak_sound post s t events peak h).2.1
  | cons op pre ih =>
    cases hstep : executeAllocatorOp op s with
    | none => simp [executeAllocatorOps, hstep] at hp
    | some step =>
      obtain ⟨s', first⟩ := step
      cases hp' : executeAllocatorOps pre s' with
      | none => simp [executeAllocatorOps, hstep, hp'] at hp
      | some p =>
        obtain ⟨u', rest⟩ := p
        cases ht : executeWithPeak (pre ++ post) s' with
        | none => simp [executeWithPeak, hstep, ht] at h
        | some tail =>
          obtain ⟨t', suffix, k⟩ := tail
          have hu : u' = u := by
            simpa [executeAllocatorOps, hstep, hp'] using congrArg (Option.map Prod.fst) hp
          have hk : max s.live.length k = peak := by
            simpa [executeWithPeak, hstep, ht] using congrArg (Option.map fun r => r.2.2) h
          exact (ih s' t' rest suffix k (hu ▸ hp') ht).trans (hk ▸ le_max_right _ _)

end Qatlib.Concepts.MatrixAccess.MatrixBackend
