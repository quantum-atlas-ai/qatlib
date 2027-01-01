/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SpinPauli.Word

@[expose] public section

/-!
# Pauli inputs with nonnegative weights and phases in the prescribed range
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.SpinPauli

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.GateBound (dim basis probe Sites Table)
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (data)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)

variable {W : Type} [Fintype W] [DecidableEq W]
  {n k D q : ℕ}

/-- The exact input convention of Eqs. (5) and (6), including the
nonnegative coefficient and the allowed phase interval. -/
def Printed (u : Terms D q) (d : Fin D ≃ Reg n) :=
  ∀ i, ∃ β θ : ℝ, 0 ≤ β ∧ θ ∈ Set.Icc 0 (2*Real.pi) ∧
    ∃ s, u.coeff i = β ∧ u.gate i = Native.phased d θ s

/-- A negative signed coefficient is absorbed by a phase π. -/
def gate (x : ℝ) (s : W → Fin 4) := if x < 0 then -word s else word s

theorem gate_unitary (x : ℝ) (s : W → Fin 4) :
    gate x s ∈ Matrix.unitaryGroup _ ℂ := by
  rw [gate]
  split
  · exact Matrix.mem_unitaryGroup_iff'.mpr (by
      rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_neg,neg_mul_neg]
      exact (word_unitary s).1)
  · exact word_unitary s

theorem weighted (x : ℝ) (s : W → Fin 4) :
    ((|x|:ℝ):ℂ) • gate x s = (x:ℂ) • word s := by
  rw [gate]
  split
  next h => rw [abs_of_neg h,Complex.ofReal_neg,neg_smul,smul_neg,neg_neg]
  next h => rw [abs_of_nonneg (le_of_not_gt h)]

theorem angle (x : ℝ) (s : W → Fin 4) :
    ∃ θ : ℝ, θ ∈ Set.Icc 0 (2*Real.pi) ∧
      gate x s = Native.phased (data W) θ (code s) := by
  have hp := Real.pi_pos
  by_cases hx : x < 0
  · refine ⟨Real.pi,⟨hp.le,by linarith⟩,?_⟩
    simp [gate,hx,Native.phased,Complex.exp_pi_mul_I,word]
  · exact ⟨0,⟨le_rfl,by positivity⟩,by simp [gate,hx,Native.phased,word]⟩

/-- A finite Pauli specification with signed real scalars encoded
using nonnegative weights and a phase of zero or π. -/
def terms (a : Fin q → ℝ) (s : Fin q → W → Fin 4) : Terms (dim W) q :=
  ⟨fun i => ((|a i|:ℝ):ℂ),fun i => gate (a i) (s i),fun i => gate_unitary (a i) (s i)⟩

theorem printed (a : Fin q → ℝ) (s : Fin q → W → Fin 4) :
    Printed (terms a s) (data W) := by
  intro i
  obtain ⟨θ,hθ,h⟩ := angle (a i) (s i)
  exact ⟨_,θ,abs_nonneg (a i),hθ,code (s i),rfl,h⟩

theorem terms_op (a : Fin q → ℝ) (s : Fin q → W → Fin 4) :
    (terms a s).op = ∑ i, (a i:ℂ) • word (s i) := by
  simp only [Terms.op,terms,weighted]

theorem hermitian (a : Fin q → ℝ) (s : Fin q → W → Fin 4) :
    (terms a s).op.IsHermitian := by
  rw [Matrix.IsHermitian,terms_op,Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul,word_adjoint,Complex.star_def,Complex.conj_ofReal]

end Qatlib.Papers.LindbladSim16.MainResults.SpinPauli
