/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Message.Signs
public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.CliffordWalk.Euler
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The mixer exponential in the computational basis

For any finite set of sites, expand the exponential of the sum
of Pauli X operators in arXiv:2110.14206v3, Eq. (2.1). The result
is the product of exactly the one-qubit amplitudes of Eq. (3.5).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Circuit

open Definitions Message
open Matrix

variable {V : Type} [DecidableEq V]

/-- Toggle one classical input bit. -/
def toggle (v : V) (x : V → Bool) : V → Bool := Function.update x v (!(x v))

theorem toggle_twice (v : V) (x : V → Bool) : toggle v (toggle v x) = x := by
  simp [toggle]

theorem toggle_comm (u v : V) (x : V → Bool) : toggle v (toggle u x) = toggle u (toggle v x) := by
  by_cases h : u = v
  · rw [h]
  · simp only [toggle,Function.update_of_ne h,Function.update_of_ne (Ne.symm h)]
    exact Function.update_comm h _ _ _

variable [Fintype V]

/-- Pauli X acting on site `v` alone. -/
def bitX (v : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.of fun x y => if toggle v x = y then 1 else 0

private theorem bitX_mul (v : V) (M : Matrix (V → Bool) (V → Bool) ℂ) (x y : V → Bool) :
    (bitX v * M) x y = M (toggle v x) y := by
  simp [bitX,Matrix.mul_apply]

theorem bitX_sq (v : V) : bitX v * bitX v = 1 := by
  ext x y
  rw [bitX_mul, Matrix.one_apply]
  simp [bitX,toggle_twice]

theorem bitX_comm (u v : V) : Commute (bitX u) (bitX v) := by
  change bitX u * bitX v = bitX v * bitX u
  ext x y
  rw [bitX_mul,bitX_mul]
  simp only [bitX,Matrix.of_apply,toggle_comm u v]

theorem bitX_hermitian (v : V) : (bitX v)ᴴ = bitX v := by
  ext x y
  have h : toggle v y = x ↔ toggle v x = y :=
    ⟨fun e => e ▸ toggle_twice v y,fun e => e ▸ toggle_twice v x⟩
  simp [bitX,conjTranspose_apply,h]

/-- The mixer Hamiltonian `B = ∑ᵥ Xᵥ`. -/
def mixer (V : Type) [DecidableEq V] [Fintype V] :=
  ∑ v : V, bitX v

theorem mixer_hermitian : (mixer V)ᴴ = mixer V := by
  simp [mixer,Matrix.conjTranspose_sum,bitX_hermitian]

private def entry (θ : ℝ) (s : Finset V) (x y : V → Bool) (u : V) : ℂ :=
  if u ∈ s then q θ (x u) (y u) else if x u = y u then 1 else 0

private theorem split_entry (θ : ℝ) (s : Finset V) (v : V) (hv : v ∉ s) (x y : V → Bool) :
    (Real.cos θ : ℂ) * (∏ u, entry θ s x y u) +
      (Real.sin θ : ℂ) * (Complex.I * ∏ u, entry θ s (toggle v x) y u) =
      ∏ u, entry θ (insert v s) x y u := by
  let c := ∏ u ∈ Finset.univ.erase v, entry θ s x y u
  have h₁ : (∏ u ∈ Finset.univ.erase v, entry θ s (toggle v x) y u) = c := by
    refine Finset.prod_congr rfl fun u hu => ?_
    simp [entry,toggle,(Finset.mem_erase.mp hu).1]
  have h₂ : (∏ u ∈ Finset.univ.erase v, entry θ (insert v s) x y u) = c := by
    refine Finset.prod_congr rfl fun u hu => ?_
    simp [entry,(Finset.mem_erase.mp hu).1]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
    ← Finset.mul_prod_erase _ (entry θ s (toggle v x) y) (Finset.mem_univ v),
    ← Finset.mul_prod_erase _ (entry θ (insert v s) x y) (Finset.mem_univ v),h₁,h₂]
  change _ * (entry θ s x y v * c) + _ = _
  simp only [entry, hv, ite_false, toggle, Function.update_self, Finset.mem_insert_self, ite_true,q]
  cases x v <;> cases y v <;> simp <;> ring

private theorem partial_mixer (θ : ℝ) (s : Finset V) (x y : V → Bool) :
    NormedSpace.exp (θ • (Complex.I • ∑ v ∈ s, bitX v)) x y = ∏ u, entry θ s x y u := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp [NormedSpace.exp_zero, Matrix.one_apply, entry, Fintype.prod_ite_zero, funext_iff]
  | @insert v s hv ih =>
    have h := Commute.sum_right s bitX (bitX v) (fun u _ => bitX_comm v u)
    rw [Finset.sum_insert hv,smul_add,smul_add,
      Matrix.exp_add_of_commute _ _ (((h.smul_left Complex.I).smul_right Complex.I).smul_left θ
        |>.smul_right θ),Qatlib.Foundations.MatrixAlgebra.CliffordWalk.exp_euler _ (bitX_sq _) θ,
      Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,bitX_mul,
      ih,ih,Complex.real_smul,Complex.real_smul,smul_eq_mul]
    exact split_entry θ s v hv x y

/-- The exact full-register exponential has a product kernel. -/
theorem mixer_entry (θ : ℝ) (x y : V → Bool) :
    NormedSpace.exp (θ • (Complex.I • mixer V)) x y = ∏ v, q θ (x v) (y v) := by
  simpa [mixer,entry] using! partial_mixer θ Finset.univ x y

end Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
