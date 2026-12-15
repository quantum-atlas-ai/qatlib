/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.PontryaginVQA16.MainResults.SKPulseDuration
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # Commuting gates for the two SK bang Hamiltonians

At the two endpoints of Eq. (10) in arXiv:1607.06473v3, the problem pulse is
diagonal in the Z basis and the transverse-field pulse is diagonal in the
product X basis. All interactions below act on the original spin register.
The ordered pair convention and the factor one half follow the SK energy model.
-/

@[expose] public section
noncomputable section
namespace Qatlib.Papers.PontryaginVQA16.SpinPulses

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.PontryaginVQA16.MainResults.SKPulseDuration
open Matrix
open scoped Matrix

/-- Spin eigenvalue in the Z basis, or in the X basis after the local basis change. -/
def spin (b : Bool) : ℝ := if b then -1 else 1

/-- Evolution of a diagonal term for the stated pulse duration. -/
def phase {n : ℕ} (t : ℝ) (term : Reg n → ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  Matrix.diagonal fun z => Complex.exp ((-Complex.I * t) * term z)

/-- The product of the actual diagonal gates adds their generators pointwise. -/
theorem phase_product {n : ℕ} (t : ℝ) (terms : List (Reg n → ℝ)) :
    (terms.map (phase t)).prod = phase t (fun z => (terms.map (fun f => f z)).sum) := by
  induction terms with
  | nil =>
    simp [phase, Matrix.diagonal_one]
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, phase,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext z
    simp [mul_add, Complex.exp_add]

/-- List all the longitudinal single-site fields and two-site interactions of Eq. (9). -/
def costTerms {n : ℕ} (J : Fin n → Fin n → ℝ) (h : Fin n → ℝ) :
    List (Reg n → ℝ) :=
  List.ofFn (fun i z => h i * spin (z i)) ++
    (List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin n => fun z : Reg n =>
      (1 / 2 : ℝ) * pairWeight J i j * spin (z i) * spin (z j)))).flatten

/-- The emitted one- and two-site gates implement the diagonal evolution at the cost endpoint. -/
theorem cost_pulse {n : ℕ} (t : ℝ) (J : Fin n → Fin n → ℝ) (h : Fin n → ℝ) :
    ((costTerms J h).map (phase t)).prod = phase t (fun z => skEnergy J h (spin ∘ z)) := by
  rw [phase_product]
  congr 1
  funext z
  rw [skEnergy_eq_pairSum]
  simp [costTerms, List.map_flatten, List.sum_flatten, List.map_ofFn,
    Function.comp_def, Fin.sum_ofFn, Finset.mul_sum, mul_assoc]

/-- The g=0 pulse contains one X rotation per site. Conjugation expresses each one-site
diagonal phase in the product X basis. -/
def mixerWord (n : ℕ) (t : ℝ) : List (Matrix (Reg n) (Reg n) ℂ) :=
  (List.ofFn (fun i : Fin n => fun z : Reg n => -spin (z i))).map
    (fun f => HadamardN n * phase t f * (HadamardN n)ᴴ)

/-- Conjugation by the product Hadamard multiplies adjacent gates in the same basis. -/
private theorem conjugated_product {n : ℕ} (ws : List (Matrix (Reg n) (Reg n) ℂ)) :
    (ws.map (fun M => HadamardN n * M * (HadamardN n)ᴴ)).prod =
      HadamardN n * ws.prod * (HadamardN n)ᴴ := by
  have ha := Matrix.mem_unitaryGroup_iff'.mp (hadamardN_unitary n)
  have hb := Matrix.mem_unitaryGroup_iff.mp (hadamardN_unitary n)
  rw [Matrix.star_eq_conjTranspose] at ha hb
  induction ws with
  | nil => simp [hb]
  | cons a ws ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    simp [mul_assoc, ← mul_assoc (HadamardN n)ᴴ (HadamardN n), ha]

/-- The finite word has n one-spin factors and realizes the full transverse-field
phase in the X eigenbasis. -/
theorem mixer_pulse (n : ℕ) (t : ℝ) :
    (mixerWord n t).length = n ∧ (mixerWord n t).prod =
      HadamardN n * phase t (fun z => -(∑ i, spin (z i))) * (HadamardN n)ᴴ := by
  constructor
  · simp [mixerWord]
  · let terms := List.ofFn (fun i : Fin n => fun z : Reg n => -spin (z i))
    change ((terms.map (fun f => HadamardN n * phase t f * (HadamardN n)ᴴ))).prod = _
    rw [show terms.map (fun f => HadamardN n * phase t f * (HadamardN n)ᴴ) =
        (terms.map (phase t)).map (fun M => HadamardN n * M * (HadamardN n)ᴴ) by
      simp [Function.comp_def], conjugated_product, phase_product]
    simp [terms, List.map_ofFn, Function.comp_def, Fin.sum_ofFn]

end Qatlib.Papers.PontryaginVQA16.SpinPulses
