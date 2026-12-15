/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.MixedFidelity

/-!
# Supported reduced states for the binary verification measurement

[MarriottWatrous2005], Section 2, p. 7, defines the reduced-state set by
partial trace of a normalized joint state supported on a projection. With
the zero outcome projection the set is empty. Lemma 5.2, p. 18, requires
a member even when that outcome has probability zero. The proof of Theorem
5.4 uses conjugates of nonzero verification projections.
-/

@[expose] public section

set_option autoImplicit false
open scoped ComplexOrder MatrixOrder
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MixedFidelity.FidelityMetric

namespace Qatlib.Papers.ArthurMerlin05.StaticGames.Fidelity

/-- Reduced verifier states of normalized joint states supported on the
specified projection as in Section 2. -/
def supportedMarginal {D E : ℕ} (P : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ)
    (ρ : Operator D) : Prop :=
  ∃ τ : Matrix (Fin D × Fin E) (Fin D × Fin E) ℂ,
    τ.PosSemidef ∧ τ.trace = 1 ∧ P * τ * P = τ ∧ PartialTrace τ = ρ

/-- A zero projector supports no trace-one state, so it has no verifier marginal. -/
theorem zero_projection_has_no_marginal {D E : ℕ} (ρ : Operator D) :
    ¬ supportedMarginal (E := E) 0 ρ := by
  rintro ⟨τ,_,ht,hs,_⟩
  simp only [Matrix.zero_mul] at hs
  rw [← hs] at ht
  simp at ht

/-- On a qubit and a one-dimensional message register, the binary pair (I,0)
is a complete orthogonal projective measurement. Its zero outcome has Born
probability zero on a normalized input and admits no marginal witness. -/
theorem zero_outcome_counterexample :
    let I := Fin 2 × Fin 1
    let P : Matrix I I ℂ := 0
    let Q : Matrix I I ℂ := 1
    let ψ := Qatlib.Foundations.PureStateMath.Ket ((0,0) : I)
    P.IsHermitian ∧ Q.IsHermitian ∧ P*P=P ∧ Q*Q=Q ∧ P*Q=0 ∧ Q*P=0 ∧ P+Q=1 ∧
      Normalized ψ ∧ (P*outerProduct ψ).trace.re=0 ∧
      ¬∃ ρ : Operator 2, supportedMarginal P ρ ∧
        (P*outerProduct ψ).trace.re ≤ Froot (PartialTrace (outerProduct ψ)) ρ ^ 2 := by
  dsimp only
  refine ⟨Matrix.isHermitian_zero,Matrix.isHermitian_one,by simp,by simp,by simp,
    by simp,by simp,normalized_ket _,by simp,?_⟩
  rintro ⟨ρ,hρ,_⟩
  exact zero_projection_has_no_marginal ρ hρ

end Qatlib.Papers.ArthurMerlin05.StaticGames.Fidelity
