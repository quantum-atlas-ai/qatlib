/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.SiteMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Entries outside the chosen site are spectators

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace OneSite



/-- Entry formula, without using the ordering of the remaining bits. -/
theorem read (U : Matrix (Fin 2) (Fin 2) ℂ) (i l : Fin D) :
    place σ j U i l = if ∀ q, q ≠ j → σ i q = σ l q then
      U (finTwoEquiv.symm (σ i j)) (finTwoEquiv.symm (σ l j)) else 0 := by
  let d := split σ j
  change blockDiagonal (fun _ : Fin n → Bool => U) (d i) (d l) = _
  have hh : (d i).2 = (d l).2 ↔ ∀ q, q ≠ j → σ i q = σ l q := by
    change (fun q => σ i (j.succAbove q)) = (fun q => σ l (j.succAbove q)) ↔ _
    constructor
    · intro h q hq
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hq
      exact congrFun h k
    · exact fun h => funext fun q => h _ (Fin.succAbove_ne _ _)
  rw [blockDiagonal_apply]
  by_cases h : (d i).2 = (d l).2
  · rw [ite_eq_left h, ite_eq_left (hh.mp h)]
    rfl
  rw [ite_eq_right h, ite_eq_right (mt hh.mpr h)]

/-- The block construction uses precisely the physical support convention
for a local Hamiltonian in the given qubit labelling. -/
theorem site (σ : Fin D ≃ (Fin (n+1) → Bool)) (j : Fin (n+1))
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    place σ j U = siteMatrix σ j (reindex finTwoEquiv finTwoEquiv U) := by
  ext i l
  rw [read]
  rfl

/-- A diagonal function of a subset of sites commutes with every
single-site observable on a complementary wire. -/
theorem support {f : Fin D → ℂ} {p : Finset (Fin (n+1))}
    (h : ∀ i l, (∀ q ∈ p, σ i q = σ l q) → f i = f l) :
    LocalOn σ p (Matrix.diagonal f) := by
  intro j hj V
  show Matrix.diagonal f * siteMatrix σ j V = siteMatrix σ j V * Matrix.diagonal f
  ext i l
  rw [diagonal_mul,mul_diagonal]
  by_cases he : ∀ q, q ≠ j → σ i q = σ l q
  · rw [h i l (fun q hq => he q (fun eq => hj (eq ▸ hq))),mul_comm]
  simp [siteMatrix,he]

/-- Any diagonal term independent of a bit commutes with every gate at that bit. -/
theorem outside {f : Fin D → ℂ} (h : ∀ i l, (∀ q, q ≠ j → σ i q = σ l q) → f i = f l)
    (U : Matrix (Fin 2) (Fin 2) ℂ) : Commute (Matrix.diagonal f) (place σ j U) := by
  show Matrix.diagonal f * place σ j U = place σ j U * Matrix.diagonal f
  ext i l
  rw [diagonal_mul,mul_diagonal,read]
  split
  · rename_i he
    rw [h i l he,mul_comm]
  · simp

end OneSite

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
