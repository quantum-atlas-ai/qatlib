/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Adaptive
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.DensityPurification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Expected cost in the original instrument model

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Progress
variable {n d : ℕ}

open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped MatrixOrder ComplexOrder

/-- A single factor for the common initial density, including mixed inputs. -/
theorem factor {ρ : Operator d} (hρ : IsDensityOperator ρ) :
    ∃ A : Operator d, A*Aᴴ=ρ ∧ mass A = 1 := by
  let A := CFC.sqrt ρ
  have he : Aᴴ=A := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have h : A*Aᴴ = ρ := by rw [he];exact CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg
  exact ⟨A,h,by rw [mass,h,hρ.2,Complex.one_re]⟩

/-- An adaptive instrument with an arbitrary finite record decoder
gives a compiled Kraus tree with the same expected costs and outputs. -/
theorem finite (S : Finset (Fin n)) {O : Fin n → Operator d}
    (ho : ∀ x, O x ∈ unitaryGroup (Fin d) ℂ) (hf : OneCall O)
    {P : InstrumentCircuit d} (hp : instrumentCircuitWellFormed P)
    {ρ : Operator d} (hρ : IsDensityOperator ρ) (r : Reader n) {t : ℝ} (ht : 0<t)
    (T : Fin n → ℝ)
    (hs : ∀ x ∈ S, 1-t^2 ≤ instrumentCircuitEventMass (O x) P ρ
      (fun b w => decide (r b w = x)))
    (hc : ∀ x ∈ S, instrumentCircuitExpectedQueries (O x) P ρ ≤ T x) :
    (S.card:ℝ)^2 ≤ S.card*((1+t)+(1+t)*S.card*t) +
      2*Real.sqrt (S.card-1:ℕ) * ∑ x ∈ S,T x := by
  obtain ⟨A,hA,ha⟩ := factor hρ
  let f : Reader n := fun b w => r b (restoreInstrumentRecord P w)
  have hi := adaptive S ho hf (compileInstrumentCircuit_wellFormed P hp)
    (fun _ => A) f ht
  rw [common S A ha] at hi
  apply hi.trans
  rw [← nsmul_eq_mul,← sum_const,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have he : correct (O x) (compileInstrumentCircuit P) A f x =
      instrumentCircuitEventMass (O x) P ρ (fun b w => decide (r b w = x)) := by
    rw [correct,hA]
    exact instrumentCircuit_compile_event _ P _ (fun b w => decide (r b w = x))
  rw [budget,ha,he,calls,hA,instrumentCircuit_compile_expected,mul_one]
  refine add_le_add (add_le_add le_rfl ?_) (mul_le_mul_of_nonneg_left (hc x hx) (by positivity))
  refine (mul_le_mul_of_nonneg_left (by linarith only [hs x hx] :
    1-instrumentCircuitEventMass (O x) P ρ (fun b w => decide (r b w = x)) ≤ t^2)
    (show 0 ≤ ((1+t)/t)*S.card by positivity)).trans_eq ?_
  field_simp

end Progress

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
