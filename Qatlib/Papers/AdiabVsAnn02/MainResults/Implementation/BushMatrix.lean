/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushMixed
public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Physical
public import Qatlib.Papers.AdiabVsAnn02.MainResults.OrderedPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Identification with a real symmetric matrix on the auxiliary sites

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

open Matrix Coherent

/-- The matrix representation includes the exact error in the spin kinetic term. -/
def operator (n : ℕ) (a : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.diagonal (fun i => diagonal n a i.val + Hermite.slope width*
    (prevEdge n i.val+edge n i.val)) + (-2*Hermite.slope width) • spinSx n

/-- The finite auxiliary matrix has real spectrum. -/
theorem operator_symm (n : ℕ) (a : ℝ) : (operator n a).IsHermitian :=
  (Matrix.isHermitian_diagonal _).add ((spinSx_isHermitian n).smul (by simp [IsSelfAdjoint]))

/-- The physical position form is exactly the matrix energy. -/
theorem mean_operator (n : ℕ) (a : ℝ) (g : ℕ → ℝ) :
    mean (StrongField.clip n g) (operator n a) = bench n a g := by
  rw [operator,mean_add,mean_diag,mean_smul,Inertia.transverse,bench,Hermite.by_parts]
  have he : (∑ i : Fin (n+1), StrongField.clip n g i^2*(diagonal n a i.val+Hermite.slope width*
      (prevEdge n i.val+edge n i.val))) =
      weighted n (diagonal n a) g+Hermite.slope width*
        weighted n (fun i => prevEdge n i+edge n i) g := by
    rw [weighted,weighted,mul_sum,← sum_add_distrib,← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [StrongField.clip]
    ring
  rw [he,pairCost,← Fin.sum_univ_eq_sum_range]
  simp only [StrongField.clip,Fin.val_castSucc,Fin.val_succ]
  ring

/-- Matrix polarization with the first argument the test column. -/
theorem mixed_mean {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} (h : A.IsHermitian)
    (u v : ι → ℝ) :
    mean (u+v) A = mean u A+mean v A+2*(u ⬝ᵥ (A *ᵥ v)) := by
  have ht : Aᵀ = A := by ext i j; simpa using h.apply i j
  have hc : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
    rw [dotProduct_mulVec,← mulVec_transpose,ht,dotProduct_comm]
  change (u+v) ⬝ᵥ (A *ᵥ (u+v)) = u ⬝ᵥ (A *ᵥ u)+v ⬝ᵥ (A *ᵥ v)+_
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,hc]
  ring

/-- Weak form of the matrix equation, valid for every test function. -/
theorem mix_operator (n : ℕ) (a : ℝ) (f g : ℕ → ℝ) :
    mix n a f g = StrongField.clip n f ⬝ᵥ (operator n a *ᵥ StrongField.clip n g) := by
  have h := mixed_mean (operator_symm n a) (StrongField.clip n f) (StrongField.clip n g)
  rw [show StrongField.clip n f+StrongField.clip n g = StrongField.clip n (f+g) from rfl,mean_operator,mean_operator,
    mean_operator,bench_add] at h
  linarith only [h]

/-- The nodal eigenvalue equation in bilinear form. -/
def State (n : ℕ) (a E : ℝ) (g : ℕ → ℝ) :=
  mass₁ n g = 1 ∧ ∀ f, mix n a f g = E*dot n f g

/-- An exact matrix eigenstate yields a unit nodal eigenstate. -/
theorem to_state (h : (∑ i, StrongField.clip n g i^2) = 1)
    (he : operator n a *ᵥ StrongField.clip n g = E • StrongField.clip n g) : State n a E g := by
  refine ⟨?_,fun f => ?_⟩
  · rw [← dot_self,← clip_dot]
    simpa only [sq,dotProduct] using h
  rw [mix_operator,he,dotProduct_smul,smul_eq_mul,clip_dot]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
