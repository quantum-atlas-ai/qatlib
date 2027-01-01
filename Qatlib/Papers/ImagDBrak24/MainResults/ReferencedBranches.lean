/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.ControlAction
import Qatlib.Foundations.Information.States.PureStateMath.Tensor

/-!
# Control branches entangled with a reference system

The linear action of a trace is specified on the promised work subspace.
This statement extends to arbitrary states of the register and a finite
reference, including states that are not product states. The normalization
also determines the measurement-record probabilities.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.ReferencedBranches

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace ExactToffoli FinalControl ControlAction

variable {N : ℕ}

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Extend a register operation by the identity on an untouched reference. -/
theorem spectator (A : Matrix (Reg N) (Reg N) ℂ) (ψ : QState (Reg N × R))
    (x : Reg N) (r : R) :
    ApplyGate (A ⊗ₖ (1 : Matrix R R ℂ)) ψ (x,r) =
      ApplyGate A (fun y => ψ (y,r)) x := by
  simp [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

/-- Any basis-wise branch guarantee with a common amplitude remains valid
on entangled inputs. The promise is needed only on nonzero coefficients. -/
theorem on_reference {w : Trace N} {q : Job} {t : Fin N} {k : ℕ} {f : Reg N → Bool}
    (hf : Independent f t) (ψ : QState (Reg N × R))
    (h : ∀ x r, ψ (x,r) ≠ 0 → Acts w q t k x (f x)) :
    ApplyGate (effect w ⊗ₖ (1 : Matrix R R ℂ)) ψ =
      scale k • ApplyGate (ideal q t f ⊗ₖ (1 : Matrix R R ℂ)) ψ := by
  funext ⟨x,r⟩
  rw [Pi.smul_apply, spectator, spectator]
  exact congrFun (on_state hf (fun y => ψ (y,r)) (fun y => h y r)) x

/-- Squared norm of a single trace on a normalized joint state. -/
theorem branch_mass {w : Trace N} {q : Job} {t : Fin N} {k : ℕ} {f : Reg N → Bool}
    (hf : Independent f t) {ψ : QState (Reg N × R)} (hψ : Normalized ψ)
    (h : ∀ x r, ψ (x,r) ≠ 0 → Acts w q t k x (f x)) :
    (∑ z, ‖ApplyGate (effect w ⊗ₖ (1 : Matrix R R ℂ)) ψ z‖^2) = ((2:ℝ)^k)⁻¹ := by
  have hu : Normalized (ApplyGate (ideal q t f ⊗ₖ (1 : Matrix R R ℂ)) ψ) :=
    normalized_applyGate
      (tensorGate_unitary (ideal_unitary q hf) (Matrix.unitaryGroup R ℂ).one_mem) hψ
  unfold Normalized at hu
  rw [on_reference hf ψ h]
  simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, hu, mul_one,
    scale, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow]

/-- Uniform branch probabilities exhaust the input mass when indexed by
all `k`-bit records. -/
theorem mass_total (k : ℕ) (w : Reg k → Trace N) (q : Reg k → Job) {t : Fin N}
    {f : Reg N → Bool} (hf : Independent f t) {ψ : QState (Reg N × R)} (hψ : Normalized ψ)
    (h : ∀ m x r, ψ (x,r) ≠ 0 → Acts (w m) (q m) t k x (f x)) :
    (∑ m, ∑ z, ‖ApplyGate (effect (w m) ⊗ₖ (1 : Matrix R R ℂ)) ψ z‖^2) = 1 := by
  have he (m : Reg k) := branch_mass hf hψ (h m)
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Reg]

/-- A trace with no native measurements has no recorded outcomes. -/
theorem no_records (xs : List (Instruction N)) : records (emit xs) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

/-- Native Clifford and T gates cannot hide a variable-angle pulse. -/
theorem no_phases (xs : List (Instruction N)) : phases (emit xs) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

/-- Chronological records of a concatenation. -/
theorem records_append (xs ys : Trace N) : records (xs ++ ys) = records xs ++ records ys :=
  List.filterMap_append

/-- Chronological angle list of a concatenation. -/
theorem phases_append (xs ys : Trace N) : phases (xs ++ ys) = phases xs ++ phases ys :=
  List.filterMap_append

/-- The event label on a measured recovery is its recorded outcome. -/
theorem erase_records (a b u : Fin N) (m : Bool) : records (erase a b u m) = [(u,m)] := by
  cases m <;> rfl

/-- Measured recovery is Clifford in every branch. -/
theorem erase_phases (a b u : Fin N) (m : Bool) : phases (erase a b u m) = [] := by
  cases m <;> rfl

end Qatlib.Papers.ImagDBrak24.MainResults.ReferencedBranches
