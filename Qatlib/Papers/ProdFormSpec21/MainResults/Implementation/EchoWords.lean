/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoLoads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two ranges of true energies on the labelled register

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


namespace EchoFamily

variable {a r : ℕ}
variable {ρ : Fin D ≃ (Fin (size a + 1) → Bool)} {p q : Fin D}


/-- Restriction of a computational basis label to all noncentral sites. -/
def word (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (p : Fin D) (i : Fin (size a)) :=
  ρ p i.succ

/-- Occupy the specified spectator word, with a fixed central bit. -/
def cell (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (b : Bool)
    (x : Fin (size a) → Bool) := ρ.symm (Fin.cases b x)

/-- The leaf word of an assigned cell recovers exactly the assignment. -/
theorem word_cell (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (b : Bool)
    (x : Fin (size a) → Bool) : word ρ (cell ρ b x) = x := by
  funext i
  simp [cell, word]

/-- The central bit and spectator word determine a basis label. -/
theorem identify (h : ρ p 0 = ρ q 0) (hx : word ρ p = word ρ q) : p = q := by
  apply ρ.injective
  funext j
  exact Fin.cases h (fun i => congrFun hx i) j

/-- The true energy at a particular configuration. -/
def level (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (p : Fin D) :=
  (if ρ p 0 then 0 else (1:ℝ)) - drop (word ρ p)

/-- The configuration attaining energy one. -/
def top (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) := cell ρ false (fun _ => false)

/-- Evaluation at the vacuum. -/
theorem level_top (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) : level ρ (top ρ) = 1 := by
  rw [level,top,word_cell,drop_zero]
  simp [cell]

/-- Every energy lies between minus one quarter and one. -/
theorem level_bounds (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (p : Fin D) :
    -(1/4) < level ρ p ∧ level ρ p ≤ 1 := by
  obtain ⟨h₁,h₂,_⟩ := drop_bounds (word ρ p)
  unfold level
  split <;> constructor <;> linarith

/-- Simplicity holds at every eigenvalue, including those remote from the top. -/
theorem simple (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) : Function.Injective (level ρ) := by
  intro p q h
  obtain ⟨hp,hp',_⟩ := drop_bounds (word ρ p)
  obtain ⟨hq,hq',_⟩ := drop_bounds (word ρ q)
  unfold level at h
  have he : ρ p 0 = ρ q 0 := by
    cases h₁ : ρ p 0 <;> cases h₂ : ρ q 0 <;> simp [h₁,h₂] at h ⊢ <;> linarith
  rw [he] at h
  exact identify he (drop_unique a (sub_right_inj.mp h))

/-- The stated gap is a lower bound on the true separation of the top level. -/
theorem isolated (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) :
    EnergyGap (level ρ) {top ρ} (spacing (size a)) := by
  intro j hj p hp
  rw [Finset.mem_singleton] at hj hp
  subst j
  rw [level_top,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (level_bounds ρ p).2),level]
  split
  · have hs : spacing (size a) ≤ 1 := by
      rw [spacing,div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) (size a)]
    linarith [(drop_bounds (word ρ p)).1]
  · rename_i h
    have hn : word ρ p ≠ (fun _ => false) := by
      intro hx
      apply hp
      apply identify (ρ:=ρ)
      · simp [top,cell,Bool.eq_false_iff.mpr h]
      · rw [top,word_cell,hx]
    linarith [(drop_bounds (word ρ p)).2.2 hn]

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
