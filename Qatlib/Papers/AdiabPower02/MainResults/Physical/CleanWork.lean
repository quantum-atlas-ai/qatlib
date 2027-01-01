/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.LocalAlphabet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The clean work subspace as a rectangular isometry

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator
variable {n m r k b : ℕ} {T δ ε a s t : ℝ}


namespace Gates

open scoped Kronecker

/-- Initialize all work wires to zero, preserving every data amplitude. -/
def embed (n m : ℕ) : Matrix (Basis n m) (Reg n) ℂ :=
  Matrix.of fun w x => if w = start m x then 1 else 0

/-- This inclusion is an isometry. -/
theorem isometry (n m : ℕ) :
    (embed n m)ᴴ * embed n m = 1 := by
  ext x y
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (start m x)]
  · simp [embed,Matrix.conjTranspose_apply,Matrix.one_apply,start]
  · intro w _ hw
    simp [embed,Matrix.conjTranspose_apply,hw]
  · simp

/-- Prepending a clean work register exactly preserves the induced operator norm. -/
theorem embed_norm (m : ℕ) (A : Matrix (Reg n) (Reg n) ℂ) :
    ‖embed n m * A‖ = ‖A‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (embed n m * A)
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (embed n m)ᴴ,
    isometry,one_mul,Matrix.l2_opNorm_conjTranspose_mul_self] at h
  nlinarith [norm_nonneg A,norm_nonneg (embed n m * A)]

/-- A gate word acts as the data block and returns the work bits to zero
for every data state, including arbitrary superpositions. -/
def Clean (p : List (Gate n m)) (A : Matrix (Reg n) (Reg n) ℂ) :=
  execute p * embed n m = embed n m * A

/-- Sequence composition on a shared, reused work register. -/
theorem Clean.then_do {p q : List (Gate n m)} {A B : Matrix (Reg n) (Reg n) ℂ}
    (hp : Clean p A) (hq : Clean q B) : Clean (p ++ q) (B * A) := by
  unfold Clean at *
  rw [append,Matrix.mul_assoc,hp,← Matrix.mul_assoc,hq,Matrix.mul_assoc]

/-- The clean-input operator error is exactly the error of the implemented block. -/
theorem Clean.error {p : List (Gate n m)} {A : Matrix (Reg n) (Reg n) ℂ}
    (hp : Clean p A) (B : Matrix (Reg n) (Reg n) ℂ) :
    ‖execute p * embed n m - embed n m * B‖ = ‖A - B‖ := by
  rw [hp,← Matrix.mul_sub,embed_norm]

/-- A data-only operator already preserves the clean embedding. -/
theorem extend_embed (m : ℕ) (A : Matrix (Reg n) (Reg n) ℂ) :
    extend m A * embed n m = embed n m * A := by
  ext ⟨u,v⟩ x
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [embed,Matrix.of_apply,extend,Matrix.kroneckerMap_apply,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,ite_mul,one_mul,zero_mul]
  by_cases h : v = fun _ => false
  · simp [h,start]
  · rw [Finset.sum_eq_single (start m x)]
    · simp [h,start]
    · intro w _ hw
      rw [ite_eq_right hw]
    · simp

end Gates

end Qatlib.Papers.AdiabPower02.MainResults.Physical
