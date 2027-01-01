/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two-angle state of the bush Hamiltonian

In the indexing of the reduced matrix, root index zero represents a true
root bit and root index one a false bit. With this ordering the amplitudes
of Eq. (44) are cosine and sine, respectively. We evaluate the two
Hamiltonians in Eqs. (41) and (42) of arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent

open Finset Matrix Real

/-- Root amplitudes in the index order of the existing bush matrix. -/
def root (α : ℝ) (i : Fin 2) := if i = 0 then cos (α/2) else sin (α/2)

/-- The physical two-angle state in the 2(n+1)-dimensional sector. -/
def joint (n : ℕ) (α θ : ℝ) (z : Fin 2 × Fin (n+1)) :=
  root α z.1 * state n θ z.2

/-- The root vector is normalized. -/
theorem root_norm (α : ℝ) : ∑ i, (root α i)^2 = 1 := by
  simp [Fin.sum_univ_two,root,cos_sq_add_sin_sq]

/-- The full product vector has unit norm. -/
theorem joint_norm (n : ℕ) (α θ : ℝ) : ∑ z, joint n α θ z ^ 2 = 1 := by
  simp only [Fintype.sum_prod_type,joint,mul_pow,← mul_sum,normalized,mul_one,root_norm]

/-- Expectation of the two-by-two field on the distinguished bit. -/
theorem root_energy (α : ℝ) : mean (root α) bushBitA = (1-sin α)/2 := by
  have he := sin_two_mul (α/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at he
  norm_num [mean,mulVec,dotProduct,Fin.sum_univ_two,bushBitA,root,he]
  linarith [sin_sq_add_cos_sq (α/2)]

/-- Evaluate the original diagonal cost, retaining the one-unit
penalty even when all n ordinary bits contribute zero. -/
theorem bush_problem (n : ℕ) (α θ : ℝ) :
    mean (joint n α θ) (bushHP n) =
      n * cos (α/2)^2 * cos (θ/2)^2 + sin (α/2)^2 := by
  rw [bushHP,mean_diag,Fintype.sum_prod_type,Fin.sum_univ_two]
  have h₁ : (1:Fin 2) ≠ 0 := by decide
  simp only [joint,root,h₁,ite_true,ite_false,decide_true,decide_false,bushCost_true,
    bushCost_false,mul_one,mul_pow,mul_assoc,← mul_sum,normalized]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,normalized,weight_mean]
  rw [← comp_prob θ]
  ring

private theorem driver_apply (n : ℕ) (α θ : ℝ) (i : Fin 2) (u : Fin (n+1)) :
    (bushH0 n *ᵥ joint n α θ) (i,u) =
      ((n:ℝ)+1) * (bushBitA *ᵥ root α) i * state n θ u +
        root α i * (bushB n *ᵥ state n θ) u := by
  unfold mulVec dotProduct
  rw [Fintype.sum_prod_type]
  have hs (j v) (x y : ℝ) : (x+y) * (root α j * state n θ v) =
      x*(root α j * state n θ v) + y*(root α j * state n θ v) := add_mul _ _ _
  simp only [bushH0,joint,hs,sum_add_distrib]
  have hl (j : Fin 2) :
      (∑ v, ((n:ℝ)+1) * bushBitA i j * (if u=v then (1:ℝ) else 0) *
        (root α j * state n θ v)) =
        ((n:ℝ)+1) * (bushBitA i j * root α j) * state n θ u := by
    simp [mul_ite,ite_mul]
    ring
  have hr (j : Fin 2) :
      (∑ v, (if i=j then (1:ℝ) else 0) * bushB n u v * (root α j * state n θ v)) =
      if i=j then root α i * (∑ v, bushB n u v * state n θ v) else 0 := by
    by_cases h : i=j
    · subst j
      simp only [ite_true,one_mul,mul_sum]
      exact sum_congr rfl fun v _ => by ring
    · simp [h]
  simp only [hl,hr,← sum_mul,← mul_sum,sum_ite_eq,mem_univ,ite_true]

/-- Exact driver energy with all n+1 clauses incident to the root. -/
theorem bush_initial (n : ℕ) (α θ : ℝ) :
    mean (joint n α θ) (bushH0 n) =
      ((n:ℝ)+1) * ((1-sin α)/2) + (n:ℝ)/2 * (1-sin θ) := by
  have h (i : Fin 2) (u : Fin (n+1)) :
      joint n α θ (i,u) * (bushH0 n *ᵥ joint n α θ) (i,u) =
        ((n:ℝ)+1) * (root α i * (bushBitA *ᵥ root α) i) * state n θ u ^ 2 +
        (root α i)^2 * (state n θ u * (bushB n *ᵥ state n θ) u) := by
    rw [driver_apply,joint]
    ring
  rw [mean,Fintype.sum_prod_type]
  simp only [h,sum_add_distrib,← mul_sum,normalized,mul_one,← sum_mul,root_norm,one_mul]
  change ((n:ℝ)+1)*mean (root α) bushBitA + mean (state n θ) (bushB n) = _
  rw [root_energy,← ordinary_driver,unit_mean]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Coherent
