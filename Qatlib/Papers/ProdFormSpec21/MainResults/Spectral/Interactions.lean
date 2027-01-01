/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.EnergyScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounding actual commutator sums by local interaction counts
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

/-- Number of terms that fail to commute with one specified
term, retaining repeated entries of the list. -/
def links (F : Matrix (Fin D) (Fin D) ℂ) : List (Matrix (Fin D) (Fin D) ℂ) → ℕ
  | [] => 0
  | G::xs => (if Commute F G then 0 else 1) + links F xs

/-- An interaction budget and norm bound on individual
terms before any summation into layers. -/
def SparseTerms (xs : List (Matrix (Fin D) (Fin D) ℂ)) (J₀ : ℝ) (d₀ : ℕ) :=
  ∀ F ∈ xs, ‖F‖ ≤ J₀ ∧ links F xs ≤ d₀

/-- The count is additive under list concatenation. -/
theorem links_append (F : Matrix (Fin D) (Fin D) ℂ)
    (xs ys : List (Matrix (Fin D) (Fin D) ℂ)) :
    links F (xs ++ ys) = links F xs + links F ys := by
  induction xs with
  | nil => simp [links]
  | cons A xs ih => rw [List.cons_append,links,links,ih,add_assoc]

/-- Removing a prefix preserves the assumed bounds. -/
theorem SparseTerms.suffix (h : SparseTerms (xs ++ ys) J₀ d₀) :
    SparseTerms ys J₀ d₀ := by
  intro A ha
  obtain ⟨hn,hl⟩ := h A (List.mem_append.mpr (.inr ha))
  rw [links_append] at hl
  exact ⟨hn,(Nat.le_add_left _ _).trans hl⟩

/-- Every nonzero commutator contributes at most twice the
product of the two term norms. -/
theorem interaction (hf : ‖F‖ ≤ J₀) (hg : ‖G‖ ≤ J₀) :
    ‖pfComm F G‖ ≤ 2*J₀^2*((if Commute F G then 0 else 1 : ℕ):ℝ) := by
  split
  next he => simp [pfComm,he.eq]
  have ht := (norm_nonneg _).trans hf
  have ha := (norm_mul_le F G).trans (mul_le_mul hf hg (norm_nonneg _) ht)
  have hb := (norm_mul_le G F).trans (mul_le_mul hg hf (norm_nonneg _) ht)
  exact (norm_sub_le _ _).trans ((add_le_add ha hb).trans_eq (by norm_num;ring))

/-- A single term commuted past the sum of a list costs only
the number of its actual noncommuting interactions. -/
theorem sum_interaction (hf : ‖F‖ ≤ J₀) (h : ∀ G ∈ ys, ‖G‖ ≤ J₀) :
    ‖pfComm F ys.sum‖ ≤ 2*J₀^2*(links F ys:ℝ) := by
  induction ys with
  | nil => simp [links,pfComm]
  | cons G ys ih =>
    have he : pfComm F (G+ys.sum) = pfComm F G + pfComm F ys.sum := by
      unfold pfComm
      rw [mul_add,add_mul]
      abel
    rw [List.sum_cons,he,links,Nat.cast_add,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (interaction hf (h G List.mem_cons_self))
      (ih (fun A ha => h A (List.mem_cons_of_mem _ ha))))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
