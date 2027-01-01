/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.PauliProducts
public import Qatlib.Papers.QImagTime19.MainResults.PauliReduction

/-!
# Odd-Y generators and odd-Y expectation values

The caption of Table X, arXiv:1901.07653v3, suggests measuring only
odd-Y Pauli strings on a real state. Each such expectation is zero.
For every domain with at least two sites there are two real product
inputs on which the symmetric matrix of the proposed fit differs.
This concerns recovery from those expectation values alone, without
extra knowledge of the state or other observables from the same shots.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.OddReadout

open Matrix PauliWords PauliProducts PauliReduction RealFit
open Qatlib.Foundations.PureStateMath.QubitPauli

variable {d : ℕ}

/-- Every odd-Y observable has zero expectation in every real input. -/
theorem vanishes {ψ : State (Basis d)} (hψ : RealState ψ)
    {w : Word d} (hw : w ∈ active d) :
    inner ℂ ψ (act (op w) ψ) = 0 := by
  have hc : star (inner ℂ ψ (act (op w) ψ)) = inner ℂ ψ (act (op w) ψ) :=
    (inner_conj_symm _ _).trans
      ((FilterIdentity.move _ _ _).trans (by rw [(PauliWords.hermitian w).eq]))
  have hn : star (inner ℂ ψ (act (op w) ψ)) = -inner ℂ ψ (act (op w) ψ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change star (∑ i, (∑ j, op w i j * amp ψ j) * star (amp ψ i)) =
      -∑ i, (∑ j, op w i j * amp ψ j) * star (amp ψ i)
    have hp (x) : star (amp ψ x) = amp ψ x := hψ x
    simp only [star_sum, star_mul, hp, op_star, ite_eq_left hw, neg_one_mul, mul_neg,
      Finset.sum_neg_distrib]
    simp [mul_comm]
  exact neg_eq_self.mp (hn.symm.trans hc)

/-- A product basis input with the same bit on every site. -/
def input (d : ℕ) (x : Fin 2) : State (Basis d) := EuclideanSpace.single (fun _ => x) 1

/-- The test inputs meet the reality and normalization hypotheses. -/
theorem valid (d : ℕ) (x : Fin 2) : RealState (input d x) ∧ ‖input d x‖ = 1 := by
  refine ⟨fun y => ?_,by simp [input]⟩
  simp [amp, input]

/-- The two generators are Y at a, optionally with Z at b. -/
def generator (a b : Fin d) (extra : Bool) : Word d :=
  fun i => if i = a then 2 else if extra ∧ i = b then 3 else 0

/-- Both generators belong to the reduced system of Eqs. (15)–(21). -/
theorem member (a b : Fin d) (extra : Bool) : generator a b extra ∈ active d := by
  have he : (Finset.univ.filter fun i => generator a b extra i = 2) = {a} := by
    ext i
    by_cases hi : i = a
    · simp [generator, hi]
    · simp [generator, hi]
      split <;> decide
  rw [active,Finset.mem_filter,occurrences,he]
  simp

private theorem pair {a b : Fin d} (h : a ≠ b) :
    op (generator a b false) * op (generator a b true) =
      op (fun i => if i = b then 3 else 0) := by
  have hz (i : Fin d) : turns (generator a b false i) (generator a b true i) = 0 := by
    by_cases h₁ : i = a <;> by_cases h₂ : i = b <;>
      simp [generator, h₁, h₂, h.symm] <;> rfl
  have he : combine (generator a b false) (generator a b true) =
      fun i => if i = b then 3 else 0 := by
    funext i
    by_cases h₁ : i = a
    · subst i
      simp [combine, generator, h]
      rfl
    · by_cases h₂ : i = b <;> simp [combine, generator, h₁, h₂, h.symm] <;> rfl
  rw [word_mul, he]
  simp [angle, hz]

/-- A single entry of S + Sᵀ distinguishes the two inputs. -/
theorem opposite {a b : Fin d} (h : a ≠ b) (x : Fin 2) :
    system op (input d x) (generator a b false) (generator a b true) =
      if x = 0 then 2 else -2 := by
  have hd : op (fun i => if i = b then 3 else 0) (fun _ => x) (fun _ => x) =
      pauliZ x x := by
    rw [op, Matrix.of_apply, Finset.prod_eq_single b]
    · simp [pauliMatrix]
    · intro i _ hi
      simp [hi, pauliMatrix]
    · simp
  have hev (A : Matrix (Basis d) (Basis d) ℂ) :
      inner ℂ (input d x) (act A (input d x)) = A (fun _ => x) (fun _ => x) := by
    simp [input, act, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Pi.single_apply, Matrix.mulVec, mul_ite]
  rw [system, Matrix.of_apply, gram_entry, (PauliWords.hermitian _).eq, pair h, hev, hd]
  fin_cases x <;> norm_num [pauliZ]

/-- Equal odd-Y readouts do not determine the real system, already at the
four-site domain size of Tables IX and X. -/
theorem table_x :
    (active 4).card = 120 ∧
    ∃ ψ φ : State (Basis 4), RealState ψ ∧ RealState φ ∧ ‖ψ‖ = 1 ∧ ‖φ‖ = 1 ∧
      (∀ w ∈ active 4, inner ℂ ψ (act (op w) ψ) = inner ℂ φ (act (op w) φ)) ∧
      ∃ u ∈ active 4, ∃ v ∈ active 4, system op ψ u v = 2 ∧ system op φ u v = -2 := by
  refine ⟨by norm_num [count], input 4 0, input 4 1, (valid _ _).1, (valid _ _).1,
    (valid _ _).2, (valid _ _).2, ?_, generator 0 1 false, member _ _ _, generator 0 1 true,
    member _ _ _, ?_, ?_⟩
  · intro w hw
    rw [vanishes (valid _ _).1 hw, vanishes (valid _ _).1 hw]
  · rw [opposite (by decide)]
    norm_num
  · rw [opposite (by decide)]
    norm_num

end Qatlib.Papers.QImagTime19.MainResults.OddReadout
