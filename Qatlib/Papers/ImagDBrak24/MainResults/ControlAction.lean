/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.ImagDBrak24.MainResults.FinalControl
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Control predicates on arbitrary data and spectator registers

One branch of a measured computation implements a scalar multiple of
the desired operator. This module connects the basis calculation to
arbitrary superpositions supported on the promised work subspace.
A reference system may be entangled with the input.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ImagDBrak24.MainResults.ControlAction

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.ReflectionCompile
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Papers.RiemannQITE25.MainResults.MeasuredFlags
open FlagErase PhaseTrace ExactToffoli FinalControl

variable {N : ℕ}

/-- Basis semantics for a trace with `k` recorded measurements. -/
def Acts (w : Trace N) (q : Job) (t : Fin N) (k : ℕ) (x : Reg N) (ok : Bool) : Prop :=
  ApplyGate (effect w) (Ket x) =
    (scale k * phaseValue q ok) • Ket (Function.update x t (output q ok (x t)))

/-- Surround a subprogram by a clean AND computation and one measured
erasure. The controls may retain arbitrary correlations with other sites. -/
theorem Acts.withFlag {w : Trace N} {x : Reg N} {a b u t : Fin N} {q : Job} {k : ℕ}
    {ok : Bool} (h : Acts w q t k (Function.update x u (x a && x b)) ok)
    (m : Bool) (hx : x u = false) (hab : a ≠ b) (ha : a ≠ u) (hb : b ≠ u)
    (hat : a ≠ t) (hbt : b ≠ t) (hut : u ≠ t) :
    Acts (relative a b u ++ w ++ erase a b u m) q t (k+1) x ok := by
  unfold Acts at h ⊢
  rw [effect_append, effect_append, applyGate_mul, applyGate_mul,
    write_clean ha hb x hx, h, Function.update_of_ne hut.symm, reflectionApplyGate_smul]
  let y := Function.update x t (output q ok (x t))
  have hy : y u = false := (Function.update_of_ne hut _ _).trans hx
  have he : Function.update (Function.update x u (x a && x b)) t (output q ok (x t)) =
      Function.update y u (y a && y b) := by
    rw [Function.update_comm hut, show y a = x a from Function.update_of_ne hat _ _,
      show y b = x b from Function.update_of_ne hbt _ _]
  rw [he, erase_written hab ha hb m y hy, smul_smul, scale, scale, pow_succ]
  congr 1
  exact mul_right_comm _ _ _

/-- The desired condition does not read the target wire. -/
def Independent (f : Reg N → Bool) (t : Fin N) : Prop :=
  ∀ x b, f (Function.update x t b) = f x

/-- The conjunction of a list of input wires ignores every other wire. -/
theorem all_update {cs : List (Fin N)} {t : Fin N} (ht : t ∉ cs) (x : Reg N) (b : Bool) :
    cs.all (Function.update x t b) = cs.all x := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    simp only [List.mem_cons, not_or] at ht
    rw [List.all_cons, List.all_cons, Function.update_of_ne (Ne.symm ht.1), ih ht.2]

/-- The ideal bit permutation. In the phase case the target is restored. -/
def transform (q : Job) (t : Fin N) (f : Reg N → Bool) (x : Reg N) : Reg N :=
  Function.update x t (output q (f x) (x t))

/-- A control predicate independent of the target gives an involution. -/
theorem transform_involutive (q : Job) {t : Fin N} {f : Reg N → Bool}
    (hf : Independent f t) : Function.Involutive (transform q t f) := by
  intro x
  unfold transform
  rw [hf, Function.update_self, Function.update_idem]
  cases q <;> simp [output]

/-- Ideal MCX or MCP. The latter is diagonal and independent of the
measurement record chosen to implement it. -/
def ideal (q : Job) (t : Fin N) (f : Reg N → Bool) : Matrix (Reg N) (Reg N) ℂ :=
  permMatrix (transform q t f) * Matrix.diagonal fun x => phaseValue q (f x)

/-- For a selected Boolean condition, MCP applies exactly the requested phase. -/
theorem ideal_phase (θ : ℝ) (m : Bool) (t : Fin N) (f : Reg N → Bool) :
    ideal (.mcp θ m) t f =
      Matrix.diagonal (fun x => if f x then Complex.exp ((θ:ℂ)*Complex.I) else 1) := by
  have h : permMatrix (transform (.mcp θ m) t f) = 1 := by
    ext x y
    simp [transform, output, permMatrix, Matrix.one_apply]
  rw [ideal, h, Matrix.one_mul]
  rfl

/-- MCX changes just the indicated target and gives no extra phase. -/
theorem ideal_mcx (t : Fin N) (f : Reg N → Bool) :
    ideal .mcx t f = permMatrix (fun x => Function.update x t (x t ^^ f x)) := by
  rw [ideal, show (fun x => phaseValue .mcx (f x)) = (fun _ => (1 : ℂ)) from rfl,
    Matrix.diagonal_one, Matrix.mul_one]
  rfl

/-- Both target actions are unitary, independent of the branch record. -/
theorem ideal_unitary (q : Job) {t : Fin N} {f : Reg N → Bool} (hf : Independent f t) :
    ideal q t f ∈ Matrix.unitaryGroup (Reg N) ℂ := by
  refine (Matrix.unitaryGroup _ _).mul_mem (permMatrix_unitary (transform_involutive q hf)) ?_
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  change star (phaseValue q (f i)) * phaseValue q (f i) = 1
  cases q with
  | mcx => simp [phaseValue]
  | mcp θ m =>
    cases h : f i <;> simp [phaseValue]
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    norm_num

/-- Computational basis action of the ideal operation. -/
theorem ideal_basis (q : Job) {t : Fin N} {f : Reg N → Bool}
    (hf : Independent f t) (x : Reg N) :
    ApplyGate (ideal q t f) (Ket x) = phaseValue q (f x) • Ket (transform q t f x) := by
  rw [ideal, applyGate_mul]
  have hd (v : Reg N → ℂ) : ApplyGate (Matrix.diagonal v) (Ket x) = v x • Ket x := by
    ext i
    by_cases hi : i = x <;> simp [applyGate_diagonal, Qatlib.Foundations.PureStateMath.Ket, hi]
  rw [hd, reflectionApplyGate_smul, applyGate_permMatrix_ket (transform_involutive q hf)]

/-- Superposition rule for the clean subspace of a measured trace. -/
theorem on_state {w : Trace N} {q : Job} {t : Fin N} {k : ℕ} {f : Reg N → Bool}
    (hf : Independent f t) (ψ : QState (Reg N))
    (h : ∀ x, ψ x ≠ 0 → Acts w q t k x (f x)) :
    ApplyGate (effect w) ψ = scale k • ApplyGate (ideal q t f) ψ := by
  rw [state_ket_expansion ψ]
  simp only [ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : ψ x = 0
  · simp [hx]
  change ψ x • ApplyGate (effect w) (Ket x) =
    scale k • (ψ x • ApplyGate (ideal q t f) (Ket x))
  rw [h x hx, ideal_basis q hf, smul_comm (scale k) (ψ x), smul_smul]
  simp only [transform, smul_smul]

end Qatlib.Papers.ImagDBrak24.MainResults.ControlAction
