/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.DiagonalEnergy
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single weighted commutator for nearest-neighbor ordered layers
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


/-- Each layer commutes with all layers except possibly its
immediate neighbors in the written product order. -/
def Chain : List (Matrix (Fin D) (Fin D) ℂ) → Prop
  | [] => True
  | F::xs => (∀ G ∈ xs.tail, Commute F G) ∧ Chain xs

/-- Weights 0, −1, −2 and so on. -/
def weighted : List (Matrix (Fin D) (Fin D) ℂ) → Matrix (Fin D) (Fin D) ℂ
  | [] => 0
  | _::xs => weighted xs - xs.sum

/-- Commutation with every summand implies commutation with
the whole finite sum. -/
theorem commutes_sum (h : ∀ G ∈ xs, Commute F G) : Commute F xs.sum := by
  induction xs with
  | nil => simp
  | cons G xs ih =>
    rw [List.sum_cons]
    exact (h G List.mem_cons_self).add_right (ih (fun A ha => h A (List.mem_cons_of_mem _ ha)))

/-- The weighted sum of a tail commutes with the preceding
layer because the possibly noncommuting neighbor has weight zero. -/
theorem commutes_weighted (h : ∀ G ∈ xs.tail, Commute F G) : Commute F (weighted xs) := by
  induction xs with
  | nil => simp [weighted]
  | cons G xs ih =>
    rw [List.tail_cons] at h
    rw [weighted]
    exact (ih (fun A ha => h A (List.tail_subset xs ha))).sub_right (commutes_sum h)

/-- The leading commutator sum on a nearest-neighbor chain is
a single commutator with the full Hamiltonian. -/
theorem leading_chain (h : Chain xs) : leading xs = pfComm (weighted xs) xs.sum := by
  induction xs with
  | nil => simp [leading,pfComm,weighted]
  | cons F xs ih =>
    rw [Chain] at h
    have he := (commutes_weighted h.1).eq
    rw [leading,weighted,List.sum_cons,ih h.2]
    unfold pfComm
    simp only [sub_mul,mul_sub,mul_add,add_mul,he]
    noncomm_ring

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
