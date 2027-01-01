/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Evaluation of the individual physical terms on selected leaf words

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


/-- At a probe set the marked leaves to one, the centre and all other leaves to zero. -/
def probe (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (S : Finset (Fin (size a))) :=
  cell ρ false (fun i => decide (i ∈ S))

/-- The central flip makes no contribution to any diagonal entry. -/
theorem pulse_off (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (p : Fin D) :
    pulse ρ p p = 0 := by
  have hn : Star.flip ρ p ≠ p := by
    intro he
    have h := Star.center ρ p
    rw [he] at h
    cases hh : ρ p 0 <;> simp [hh] at h
  simp [pulse,OneSite.bitFlip,Star.switch,hn]

/-- The strength of the term's spectator coefficient. -/
def coefficient : Tag a → ℝ
  | .inl _ => charge (size a) (a^3)
  | .inr none => 0
  | .inr (some j) => weight j

/-- On the probe word, measuring the triple is exactly the test for containment. -/
theorem tap_probe (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (b : Bool)
    (u : Triple a) (S : Finset (Fin (size a))) :
    tap b u (word ρ (probe ρ S)) = if tags b u ⊆ S then charge (size a) (a^3) else 0 := by
  simp [tap,probe,word_cell,Finset.subset_iff]

/-- Subtracting the vacuum value removes the fields and isolates each subset response. -/
theorem response (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (w : Tag a)
    (S : Finset (Fin (size a))) :
    term ρ w (probe ρ ∅) (probe ρ ∅) - term ρ w (probe ρ S) (probe ρ S) =
      if leaves w ⊆ S then (coefficient w:ℂ) else 0 := by
  have hz (T : Finset (Fin (size a))) : Star.sign ρ (probe ρ T) = 1 := by
    simp [probe,cell,Star.sign]
  rcases w with (⟨b,u⟩|(_|j))
  · have ht : ¬ tags b u ⊆ ∅ := by
      intro hh
      have hm := Finset.card_le_card hh
      rw [tags_card,Finset.card_empty] at hm
      omega
    simp only [term,drive,Matrix.sub_apply,Matrix.smul_apply,pulse_off,smul_zero,data_entry,ite_true,
      tap_probe,ite_eq_right ht,leaves,coefficient]
    by_cases hh : tags b u ⊆ S <;> simp [hh]
  · simp [term,field,data_entry,hz,coefficient]
  have hh (T : Finset (Fin (size a))) :
      bias ρ j (probe ρ T) = if j ∈ T then weight j else 0 := by
    simp [bias,probe,word_cell]
  simp only [term,trim,data_entry,ite_true,Pi.sub_apply,correction,hz,hh,leaves,coefficient,
    Finset.singleton_subset_iff]
  by_cases hj : j ∈ S <;> simp [hj]

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
