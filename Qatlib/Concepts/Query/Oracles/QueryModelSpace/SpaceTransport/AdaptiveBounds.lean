/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Oracles.QueryModelSpace.SpaceTransport.CleanRegister
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.AdaptiveQuery.AdaptiveQueryConsumers

@[expose] public section

/-!
# Clean workspace bounds for finite adaptive Boolean queries

A well-formed observed tree runs on the bit oracle with an arbitrary finite clean workspace.
Deferred measurement stores its branches in an enlarged history register and uses exactly the
maximum query depth of the tree, with padding on shorter branches. The same compiled word,
fixed input, and output event give the acceptance polynomial and the negative-weight adversary
bound. The query budget is the worst-path count for the finite tree.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.QueryModelSpace.SpaceTransport

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.QueryMachinery

variable {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- One fixed unitary compilation preserves the adaptive readout at every oracle input.
Its acceptance polynomial is multilinear and has degree at most twice the query count of
that very word. The original workspace starts in the indicated basis state. -/
theorem clean_adaptive_compilation (hn : 0 < n)
    (P : ObservedCircuit ((Fin n × Bool) × W)) (hP : observedWellFormed P)
    (ψ : QState (Fin n × Bool)) (hψ : Normalized ψ) (w₀ : W) :
    ∃ (R : ℕ) (C : Circuit ((Fin n × Bool) × (W × Fin (R + 1) × Bool))),
      let φ := deferredObservedInput (R := R) (TensorState ψ (Ket w₀))
      let E := adaptiveObservedHistoryEvent P R
      let p := booleanAcceptancePolynomial C φ E
      IsUnitaryCircuit C ∧ Normalized φ ∧
      QueryCount C = observedQueryDepth P ∧
      p.totalDegree ≤ 2 * QueryCount C ∧
      (∀ d : Fin n →₀ ℕ, p.coeff d ≠ 0 → ∀ i, d i ≤ 1) ∧
      (∀ f : Fin n → Bool,
        ∀ t ∈ observedTraces (workspaceBitOracle (W := W) f) P (TensorState ψ (Ket w₀)),
          t.queries ≤ QueryCount C) ∧
      ∀ f : Fin n → Bool,
        MvPolynomial.eval (fun i => if f i then (1 : ℝ) else 0) p =
          MeasureProb (Run (workspaceBitOracle (W := W × Fin (R + 1) × Bool) f) C φ) E ∧
        MeasureProb (Run (workspaceBitOracle (W := W × Fin (R + 1) × Bool) f) C φ) E =
          observedAcceptance (workspaceBitOracle (W := W) f) P (TensorState ψ (Ket w₀)) := by
  let _ : Nonempty W := ⟨w₀⟩
  obtain ⟨R, C, hC, hcost, _, hfull⟩ :=
    observed_query_same_cost_full_branch_purification n W P hn hP
  let η := TensorState ψ (Ket w₀)
  let φ := deferredObservedInput (R := R) η
  let E := adaptiveObservedHistoryEvent P R
  have ⟨hd, hm, he⟩ := acceptance_boolean_multilinearization_preserves_run C φ E
  exact ⟨R, C, hC, deferredObservedInput_normalized (normalized_tensorState hψ (normalized_ket w₀)),
    hcost, hd, hm, fun f => hcost.symm ▸ observed_query_depth_all_trace_bound n W P f η, fun f =>
      ⟨he f, observed_full_history_acceptance_transport P R C f η (hfull f η).1 (hfull f η).2⟩⟩

/-- If every polynomial approximating the promised Boolean output has degree at least
`d`, the clean-workspace adaptive tree needs at least `d / 2` queries in the sense
`d ≤ 2 * observedQueryDepth P`. The promise can be a proper subset of the Boolean cube. -/
theorem clean_adaptive_polynomial_lower_bound {X : Type}
    (hn : 0 < n) (input : X → Fin n → Bool) (target : X → Bool)
    (P : ObservedCircuit ((Fin n × Bool) × W)) (hP : observedWellFormed P)
    (ψ : QState (Fin n × Bool)) (hψ : Normalized ψ) (w₀ : W) (ε : ℝ) (d : ℕ)
    (hdegree : ∀ p : MvPolynomial (Fin n) ℝ,
      (∀ x, |MvPolynomial.eval (fun i => if input x i then (1 : ℝ) else 0) p -
        (if target x then 1 else 0)| ≤ ε) → d ≤ p.totalDegree)
    (hsuccess : ∀ x,
      |observedAcceptance (workspaceBitOracle (W := W) (input x)) P (TensorState ψ (Ket w₀)) -
        (if target x then 1 else 0)| ≤ ε) :
    d ≤ 2 * observedQueryDepth P := by
  obtain ⟨R, C, _, _, hcost, hd, _, _, hread⟩ := clean_adaptive_compilation hn P hP ψ hψ w₀
  rw [← hcost]
  exact (hdegree _ (fun x => by rw [(hread (input x)).1, (hread (input x)).2]; exact hsuccess x)).trans hd

/-- Every Hermitian negative-adversary witness that vanishes on equal-output pairs gives
the Boolean bounded-error lower bound in the clean-workspace adaptive model. The witness
and the bound depend on the promise and error, with no factor for ancillary dimension. -/
theorem clean_adaptive_negative_adversary_lower_bound
    {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (hn : 0 < n) (input : X → Fin n → Bool) (target : X → Bool) (Γ : Matrix X X ℂ)
    (hΓ : Γ.IsHermitian) (hz : ∀ x y, target x = target y → Γ x y = 0)
    (P : ObservedCircuit ((Fin n × Bool) × W)) (hP : observedWellFormed P)
    (ψ : QState (Fin n × Bool)) (hψ : Normalized ψ) (w₀ : W)
    (ε : ℝ) (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1 / 2)
    (hsuccess : ∀ x, if target x then
      1 - ε ≤ observedAcceptance (workspaceBitOracle (W := W) (input x)) P
        (TensorState ψ (Ket w₀))
      else observedAcceptance (workspaceBitOracle (W := W) (input x)) P
        (TensorState ψ (Ket w₀)) ≤ ε) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * ‖Γ‖ ≤
      2 * observedQueryDepth P * advFilterBound input Γ := by
  obtain ⟨R, C, hC, hφ, hcost, _, _, _, hread⟩ := clean_adaptive_compilation hn P hP ψ hψ w₀
  let φ := deferredObservedInput (R := R) (TensorState ψ (Ket w₀))
  let E := adaptiveObservedHistoryEvent P R
  have hs : ∀ x, 1 - ε ≤ MeasureProb
      (Run (workspaceBitOracle (W := W × Fin (R + 1) × Bool) (input x)) C φ)
      (if target x then E else Eᶜ) := by
    intro x
    let v := Run (workspaceBitOracle (W := W × Fin (R + 1) × Bool) (input x)) C φ
    have hx := hsuccess x
    have hr : MeasureProb v E = _ := (hread (input x)).2
    rw [← hr] at hx
    change 1 - ε ≤ MeasureProb v (if target x then E else Eᶜ)
    cases ht : target x
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      have hv : Normalized v := hC.normalized_run (workspaceBitOracle_unitary (input x)) hφ
      have hsum : MeasureProb v E + MeasureProb v Eᶜ = 1 := by
        rw [← measureProb_union _ disjoint_compl_right, Finset.union_compl, measureProb_univ hv]
      linarith
    · simpa only [ht, ↓reduceIte] using hx
  rw [← hcost]
  exact negative_adversary_actual_bounded_error_circuit_lower_bound
    X (W × Fin (R + 1) × Bool) n input Γ target C φ E ε hΓ hz hC hφ he₀ he₁ hs

end Qatlib.Concepts.QueryModelSpace.SpaceTransport
