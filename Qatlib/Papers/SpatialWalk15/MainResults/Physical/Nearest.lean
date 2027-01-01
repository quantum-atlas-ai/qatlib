/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.Coordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering genuine eigenvalues from a trial vector

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- Coefficient of a shifted residual in the same eigenbasis. -/
theorem coefficient (hh : H.IsHermitian) (i : V) (x : EuclideanSpace ℂ V) (a : ℝ) :
    ⟪hh.eigenvectorBasis i,op (shifted H a) x⟫_ℂ =
      ((hh.eigenvalues i-a:ℝ):ℂ) * ⟪hh.eigenvectorBasis i,x⟫_ℂ := by
  rw [shifted_eval,inner_sub_right,← test_hermitian hh,basis_level hh,inner_smul_left,
    Complex.conj_ofReal,inner_smul_right,Complex.ofReal_sub,sub_mul]

/-- The residual cannot be smaller than the distance to the spectrum
multiplied by the norm of the trial vector. -/
theorem distance_lower (hh : H.IsHermitian) (hb : 0 ≤ b)
    (hd : ∀ i, b ≤ |hh.eigenvalues i-a|) (x : EuclideanSpace ℂ V) :
    b*‖x‖ ≤ ‖op (shifted H a) x‖ := by
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,← hh.eigenvectorBasis.sum_sq_norm_inner_right x,
    ← hh.eigenvectorBasis.sum_sq_norm_inner_right (op (shifted H a) x),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coefficient hh,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hb (abs_nonneg _)).mpr (hd i)) (sq_nonneg _)

/-- Locate a level of the actual finite Hamiltonian. -/
theorem nearest [Nonempty V] (hh : H.IsHermitian) (hx : ‖x‖ = 1)
    (ha : ‖op (shifted H a) x‖ ≤ b) : ∃ i, |hh.eigenvalues i-a| ≤ b := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => |hh.eigenvalues i-a|) Finset.univ_nonempty
  have he := distance_lower (a := a) hh (abs_nonneg _) (fun j => hi j (Finset.mem_univ j)) x
  rw [hx,mul_one] at he
  exact ⟨i,he.trans ha⟩

/-- The principal level dominates the eigenvalue of every unit eigenstate. -/
def Principal (H : Matrix V V ℂ) (v : EuclideanSpace ℂ V) (a : ℝ) :=
  H.IsHermitian ∧ ‖v‖ = 1 ∧ op H v = (a:ℂ) • v ∧
    ∀ (b : ℝ) (x : EuclideanSpace ℂ V), ‖x‖ = 1 → op H x = (b:ℂ) • x → b ≤ a

/-- A basis level maximizing the real eigenvalues obeys the principal
condition for all eigenvectors, not just the basis vectors. -/
theorem highest [Nonempty V] (hh : H.IsHermitian) :
    ∃ i, Principal H (hh.eigenvectorBasis i) (hh.eigenvalues i) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ hh.eigenvalues Finset.univ_nonempty
  refine ⟨i,hh,hh.eigenvectorBasis.orthonormal.norm_eq_one i,basis_level hh i,?_⟩
  intro b x hx he
  have hz : ‖op (shifted H b) x‖ ≤ 0 := by rw [shifted_eval,he,sub_self,norm_zero]
  obtain ⟨j,hj⟩ := nearest hh hx hz
  linarith [hi j (Finset.mem_univ j),(abs_le.mp hj).1]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
