/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.StrengthSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A layer crossing estimate from products of incidence strengths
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


/-- Commuting one term across a later layer costs at most twice
the product of the strengths, summed over the term's sites. -/
theorem charge_against_sum (h : ∀ b ∈ vs,
    Disjoint (sites a₀) (sites b) → Commute (op a₀) (op b)) :
    ‖pfComm (op a₀) (vs.map op).sum‖ ≤
      2*∑ j, contribution op sites a₀ j * strength op sites j vs := by
  induction vs with
  | nil => simp [strength,pfComm]
  | cons b vs ih =>
    have he : pfComm (op a₀) (op b + (vs.map op).sum) =
        pfComm (op a₀) (op b) + pfComm (op a₀) (vs.map op).sum := by
      unfold pfComm
      rw [mul_add,add_mul]
      abel
    rw [List.map_cons,List.sum_cons,he]
    simp only [strength,mul_add,Finset.sum_add_distrib]
    exact (norm_add_le _ _).trans (add_le_add (charge_pair (h b List.mem_cons_self))
      (ih (fun c hc => h c (List.mem_cons_of_mem _ hc))))

/-- The commutator between one layer and a sum of later layers
is controlled by the cross term of their squared site strengths. -/
theorem charge_crossing (h : ∀ a ∈ us, ∀ b ∈ vs,
    Disjoint (sites a) (sites b) → Commute (op a) (op b)) :
    ‖pfComm (us.map op).sum (vs.map op).sum‖ ≤
      2*∑ j, strength op sites j us * strength op sites j vs := by
  induction us with
  | nil => simp [strength,pfComm]
  | cons a us ih =>
    have he : pfComm (op a + (us.map op).sum) (vs.map op).sum =
        pfComm (op a) (vs.map op).sum + pfComm (us.map op).sum (vs.map op).sum := by
      unfold pfComm
      rw [add_mul,mul_add]
      abel
    rw [List.map_cons,List.sum_cons,he]
    simp only [strength,add_mul,Finset.sum_add_distrib,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (charge_against_sum (h a List.mem_cons_self))
      (ih (fun c hc => h c (List.mem_cons_of_mem _ hc))))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
