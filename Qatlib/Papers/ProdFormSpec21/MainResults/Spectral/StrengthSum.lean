/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SiteStrength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Assigning commutator costs to actual common support sites
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
variable {τ : Type*} {N : ℕ} {J₀ : ℝ}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs : List (List τ)} {a₀ b₀ : τ}


/-- A supported term is charged at least once in the total site budget. -/
theorem charge_term (h : op a₀ ≠ 0 → (sites a₀).Nonempty) :
    ‖op a₀‖ ≤ ∑ j, contribution op sites a₀ j := by
  by_cases hz : op a₀ = 0
  · rw [hz,norm_zero]
    exact Finset.sum_nonneg fun j _ => contribution_nonneg _ _ _ j
  obtain ⟨j,hj⟩ := h hz
  have hl := Finset.single_le_sum
    (fun i _ => contribution_nonneg op sites a₀ i) (Finset.mem_univ j)
  simpa only [contribution,hj,ite_true] using hl

/-- The norm of a sum of local terms is bounded by the sum of
strengths over sites, without a term count or support size bound. -/
theorem charge_sum (h : Supported op sites us) :
    ‖(us.map op).sum‖ ≤ ∑ j, strength op sites j us := by
  induction us with
  | nil => simp [strength]
  | cons a us ih =>
    have ht : Supported op sites us := h.restrict (fun _ ha => List.mem_cons_of_mem _ ha)
    simp only [List.map_cons,List.sum_cons,strength,Finset.sum_add_distrib]
    exact (norm_add_le _ _).trans (add_le_add (charge_term (h.1 a List.mem_cons_self)) (ih ht))

/-- A nonzero bracket can be charged to a common site. This
controls the ordered product using weighted incidences rather
than an unweighted count of interactions. -/
theorem charge_pair (h : Disjoint (sites a₀) (sites b₀) → Commute (op a₀) (op b₀)) :
    ‖pfComm (op a₀) (op b₀)‖ ≤
      2*∑ j, contribution op sites a₀ j * contribution op sites b₀ j := by
  have hp (j : Fin N) := mul_nonneg
    (contribution_nonneg op sites a₀ j) (contribution_nonneg op sites b₀ j)
  by_cases hd : Disjoint (sites a₀) (sites b₀)
  · rw [pfComm,(h hd).eq,sub_self,norm_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => hp j)
  obtain ⟨j,hj,hk⟩ := Finset.not_disjoint_iff.mp hd
  have hl := Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ j)
  have hv : ‖op a₀‖*‖op b₀‖ ≤ ∑ i, contribution op sites a₀ i * contribution op sites b₀ i := by
    simpa only [contribution,hj,hk,ite_true] using hl
  refine (comm_bound le_rfl le_rfl).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (by norm_num)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
