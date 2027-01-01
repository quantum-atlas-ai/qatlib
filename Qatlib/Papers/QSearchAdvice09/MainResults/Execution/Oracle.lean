/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Coherent advice with an arbitrary unitary completion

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

open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Strategy
open Progress
variable {n d : ℕ}

namespace Unknown
variable {p : Fin n → ℝ}

/-- The source's promise concerns one column. No assumption is made on
the unused columns beyond unitarity of the supplied oracle. -/
def Supplies (a : Fin n) (U : Operator n) (p : Fin n → ℝ) : Prop :=
  ∀ x, U x a = (Real.sqrt (p x) : ℂ)

theorem available (a : Fin n) (hp : IsProbDist n p) :
    ∃ U : Operator n, U ∈ unitaryGroup (Fin n) ℂ ∧ Supplies a U p := by
  let ψ : QState (Fin n) := fun x => (Real.sqrt (p x) : ℂ)
  have he : ∑ x, ‖ψ x‖^2 = 1 := by
    simp only [ψ,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hp.1 _),hp.2]
  exact Qatlib.Concepts.CoherentSim.ResetDiscard.existsUnitaryColumn a ψ he

variable (e : Layout n d)

/-- Reorder wires to exhibit an untouched response register. -/
def address : Fin d ≃ Fin n × (Fin 2 × Unit) :=
  e.trans (Equiv.prodAssoc _ _ _)

/-- One call to U tensored with the identity. -/
def extend (U : Operator n) : Operator d :=
  (Matrix.blockDiagonal fun _ : Fin 2 × Unit => U).submatrix (address e) (address e)

theorem inverse (U : Operator n) : (extend e U)ᴴ = extend e Uᴴ := by
  rw [extend,Matrix.conjTranspose_submatrix,Matrix.blockDiagonal_conjTranspose]
  rfl

theorem unitary {U : Operator n} (hu : U ∈ unitaryGroup (Fin n) ℂ) :
    extend e U ∈ unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,inverse,
    extend,extend,Matrix.submatrix_mul_equiv,← Matrix.blockDiagonal_mul]
  have he : Uᴴ * U = 1 := hu.1
  change (Matrix.blockDiagonal fun _ : Fin 2 × Unit => Uᴴ * U).submatrix _ _ = _
  rw [he]
  change (Matrix.blockDiagonal (1 : Fin 2 × Unit → Operator n)).submatrix _ _ = _
  rw [Matrix.blockDiagonal_one,Matrix.submatrix_one_equiv]

theorem at_slot (U : Operator n) (x a : Fin n) :
    extend e U (slot e x) (slot e a) = U x a := by
  change (if ((e (slot e x)).1.2,(e (slot e x)).2) =
    ((e (slot e a)).1.2,(e (slot e a)).2) then U (e (slot e x)).1.1 (e (slot e a)).1.1
    else 0) = _
  simp [slot]

theorem chance_eq {a : Fin n} {U : Operator n} (hp : IsProbDist n p)
    (hs : Supplies a U p) (i : ℕ) (x : Fin n) :
    chance e (extend e U) (slot e a) i x =
      amplSuccessProb (Real.arcsin (Real.sqrt (p x))) i := by
  rw [chance,MeasureProb,sum_singleton,BornProb,preparedAAState,applyGate_eq_mulVec_ket,
    at_slot,hs x,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hp.1 _)]

end Unknown
end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
