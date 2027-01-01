/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.OverlapCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From locality and incidence to the number of competing terms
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
variable {c₀ W₀ r₀ : ℕ}


/-- A bounded number of incident terms per site controls the total
length of any input list of nonempty supports. -/
theorem incidence_length (h : ∀ a ∈ us, (sites a).Nonempty)
    (hd : ∀ j, incidence sites j us ≤ c₀) : us.length ≤ c₀*N := by
  have hh (vs : List τ) (hs : ∀ a ∈ vs, (sites a).Nonempty) :
      vs.length ≤ ∑ i, incidence sites i vs := by
    induction vs with
    | nil => simp [incidence]
    | cons a vs ih =>
      simp only [List.length_cons,incidence,Finset.sum_add_distrib]
      rw [add_comm vs.length]
      refine Nat.add_le_add (one_visit ?_) (ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)))
      obtain ⟨j,hj⟩ := hs a List.mem_cons_self
      exact fun hu => Finset.disjoint_left.mp hu (Finset.mem_univ j) hj
  refine (hh us h).trans ((Finset.sum_le_sum (fun i _ => hd i)).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_id,mul_comm]

/-- Terms of arity at most k and site incidence at most d meet
at most kd other terms, counting the specified term itself. -/
theorem overlap_bound (h : (sites a₀).card ≤ k)
    (hd : ∀ j, incidence sites j us ≤ c₀) : overlapCount sites a₀ us ≤ k*c₀ := by
  have hh (vs : List τ) : overlapCount sites a₀ vs ≤ ∑ j ∈ sites a₀, incidence sites j vs := by
    induction vs with
    | nil => simp [overlapCount,incidence]
    | cons b vs ih =>
      simp only [overlapCount,incidence,Finset.sum_add_distrib]
      refine Nat.add_le_add ?_ ih
      split
      · exact Nat.zero_le _
      next hn => exact one_visit hn
  refine (hh us).trans ((Finset.sum_le_sum (fun i _ => hd i)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  exact Nat.mul_le_mul_right _ h

/-- Each site strength is bounded by the individual term norm
times the actual incidence. -/
theorem incidence_strength (h : ∀ a ∈ us, ‖op a‖ ≤ J₀)
    (j : Fin N) : strength op sites j us ≤ J₀*incidence sites j us := by
  induction us with
  | nil => simp [strength,incidence]
  | cons a us ih =>
    rw [strength,incidence,Nat.cast_add,mul_add]
    refine add_le_add ?_ (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
    by_cases hj : j ∈ sites a <;> simp [contribution,hj,h a List.mem_cons_self]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
