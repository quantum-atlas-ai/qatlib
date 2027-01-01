/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Interactions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit norm bounds for an arbitrary grouping of local terms
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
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
variable {xs ys : List (Matrix (Fin D) (Fin D) ℂ)}
open scoped Classical
variable {d₀ N : ℕ} {J₀ : ℝ} {gs : List (List (Matrix (Fin D) (Fin D) ℂ))}

/-- The chosen grouping of elementary local terms into
matrix layers, in their written product order. -/
def grouped (gs : List (List (Matrix (Fin D) (Fin D) ℂ))) := gs.map List.sum

/-- Grouping leaves the total Hamiltonian unchanged. -/
theorem grouped_sum (gs : List (List (Matrix (Fin D) (Fin D) ℂ))) :
    (grouped gs).sum = gs.flatten.sum := by
  induction gs with
  | nil => rfl
  | cons xs gs ih => rw [grouped,List.map_cons,List.sum_cons,List.flatten_cons,List.sum_append,← ih];rfl

/-- The sum of m elementary terms of norm at most J has
operator norm at most mJ. -/
theorem local_sum (h : ∀ F ∈ xs, ‖F‖ ≤ J₀) :
    ‖xs.sum‖ ≤ J₀*xs.length := by
  induction xs with
  | nil => simp
  | cons F xs ih =>
    rw [List.sum_cons,List.length_cons,Nat.cast_succ]
    exact (norm_add_le _ _).trans ((add_le_add (h F List.mem_cons_self)
      (ih (fun G hg => h G (List.mem_cons_of_mem _ hg)))).trans_eq (by ring))

/-- Commuting the sum of one layer past all following layers
has a linear interaction charge in the first layer's size. -/
theorem cross_interaction (h : SparseTerms (xs ++ ys) J₀ d₀) :
    ‖pfComm xs.sum ys.sum‖ ≤ 2*J₀^2*d₀*xs.length := by
  induction xs with
  | nil => simp [pfComm]
  | cons F xs ih =>
    have hsf : SparseTerms ([F] ++ (xs ++ ys)) J₀ d₀ := h
    obtain ⟨hf,hh⟩ := hsf F (List.mem_cons_self)
    rw [links_append,links_append] at hh
    have h₁ : links F ys ≤ d₀ := by omega
    have h₂ := (sum_interaction hf (fun G hg => (hsf.suffix.suffix G hg).1)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast h₁ : (links F ys:ℝ) ≤ d₀) (by positivity))
    have he : pfComm (F+xs.sum) ys.sum = pfComm F ys.sum + pfComm xs.sum ys.sum := by
      unfold pfComm
      rw [add_mul,mul_add]
      abel
    rw [List.sum_cons,he,List.length_cons,Nat.cast_succ]
    exact (norm_add_le _ _).trans ((add_le_add h₂ (ih hsf.suffix)).trans_eq (by ring))

/-- Both measured layer sums are linear in the total number
of elementary terms, regardless of the grouping. -/
theorem grouped_bounds (h : SparseTerms gs.flatten J₀ d₀) :
    mass (grouped gs) ≤ J₀*gs.flatten.length ∧
    budget (grouped gs) ≤ 2*J₀^2*d₀*gs.flatten.length := by
  induction gs with
  | nil => simp [grouped,mass,budget]
  | cons xs gs ih =>
    rw [List.flatten_cons] at h
    obtain ⟨ha,hb⟩ := ih h.suffix
    have he : grouped (xs::gs) = xs.sum :: grouped gs := rfl
    rw [he,mass,budget,grouped_sum,List.flatten_cons,List.length_append,Nat.cast_add,
      mul_add,mul_add]
    exact ⟨add_le_add (local_sum (fun F hf => (h F (List.mem_append.mpr (.inl hf))).1)) ha,
      add_le_add (cross_interaction h) hb⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
