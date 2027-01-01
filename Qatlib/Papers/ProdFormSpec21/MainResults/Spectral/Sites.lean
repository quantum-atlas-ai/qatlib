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
# Locality from support size, incidence degree and disjoint commutation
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
variable {support : Matrix (Fin D) (Fin D) ℂ → Finset (Fin N)}

/-- Number of elementary terms touching one site. Repetitions
are counted just as in the product formula. -/
def visits (support : Matrix (Fin D) (Fin D) ℂ → Finset (Fin N)) (i : Fin N) :
    List (Matrix (Fin D) (Fin D) ℂ) → ℕ
  | [] => 0
  | A::xs => (if i ∈ support A then 1 else 0) + visits support i xs

/-- A shared site gives at least one incidence. -/
theorem one_visit {s t : Finset (Fin N)} (h : ¬Disjoint s t) :
    1 ≤ ∑ i ∈ s, if i ∈ t then 1 else 0 := by
  rw [Finset.disjoint_left] at h
  push Not at h
  obtain ⟨i,hi,hj⟩ := h
  exact le_trans (by simp [hj]) (Finset.single_le_sum (f := fun i => if i ∈ t then 1 else 0)
    (fun _ _ => Nat.zero_le _) hi)

/-- Failure to commute requires a shared site, so the
interaction count is bounded by the incidence sum over
the support of the chosen term. -/
theorem links_le_visits (h : ∀ G ∈ xs,
    Disjoint (support F) (support G) → Commute F G) :
    links F xs ≤ ∑ i ∈ support F, visits support i xs := by
  induction xs with
  | nil => simp [links,visits]
  | cons G xs ih =>
    simp only [links,visits,Finset.sum_add_distrib]
    refine Nat.add_le_add ?_ (ih (fun A ha => h A (List.mem_cons_of_mem _ ha)))
    split
    · exact Nat.zero_le _
    next hn => exact one_visit (fun hd => hn (h G List.mem_cons_self hd))

/-- Summed site incidence bounds the total number of
nonempty local terms. -/
theorem length_le_visits (h : ∀ F ∈ xs, (support F).Nonempty) :
    xs.length ≤ ∑ i, visits support i xs := by
  induction xs with
  | nil => simp [visits]
  | cons F xs ih =>
    simp only [List.length_cons,visits,Finset.sum_add_distrib]
    rw [add_comm xs.length]
    refine Nat.add_le_add (one_visit ?_) (ih (fun A ha => h A (List.mem_cons_of_mem _ ha)))
    obtain ⟨i,hi⟩ := h F List.mem_cons_self
    exact fun hd => Finset.disjoint_left.mp hd (Finset.mem_univ i) hi

/-- With d terms per site the total is at most dN. -/
theorem degree_length (h : ∀ F ∈ xs, (support F).Nonempty)
    (hd : ∀ i, visits support i xs ≤ d₀) : xs.length ≤ d₀*N := by
  refine (length_le_visits h).trans ((Finset.sum_le_sum (fun i _ => hd i)).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.cast_id,mul_comm]

/-- With support at most k and degree at most d, each term
has at most kd noncommuting partners. -/
theorem degree_links (h : ∀ F ∈ xs, ‖F‖ ≤ J₀ ∧ (support F).card ≤ k)
    (hd : ∀ i, visits support i xs ≤ d₀)
    (hc : ∀ F ∈ xs, ∀ G ∈ xs, Disjoint (support F) (support G) → Commute F G) :
    SparseTerms xs J₀ (k*d₀) := by
  intro F hF
  refine ⟨(h F hF).1,(links_le_visits (hc F hF)).trans ?_⟩
  refine (Finset.sum_le_sum (fun i _ => hd i)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (h F hF).2

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
