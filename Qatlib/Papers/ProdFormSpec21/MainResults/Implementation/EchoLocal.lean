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
# Support of each summand in the labelled physical register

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


/-- The triple charges read only their three specified leaves. -/
theorem tap_local (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (b : Bool) (u : Triple a) :
    LocalOn ρ (wires (.inl (b,u))) (data (fun i => tap b u (word ρ i))) := by
  apply data_local
  intro p q he
  have hh (j) (hj : j ∈ tags b u) : word ρ p j = word ρ q j :=
    he _ ((mem_succ (.inl (b,u)) j).mpr hj)
  have hi : (∀ j ∈ tags b u, word ρ p j = true) ↔ (∀ j ∈ tags b u, word ρ q j = true) :=
    ⟨fun h j hj => (hh j hj).symm.trans (h j hj),fun h j hj => (hh j hj).trans (h j hj)⟩
  simp only [tap,hi]

/-- Every ungrouped matrix satisfies the physical locality definition. -/
theorem local_term (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (w : Tag a) :
    LocalOn ρ (wires w) (term ρ w) := by
  rcases w with (⟨b,u⟩|(_|j))
  · intro j hj U
    have hn : j ≠ 0 := by
      rintro rfl
      exact hj ((mem_zero _).mpr rfl)
    have hx : Commute (pulse ρ) (siteMatrix ρ j U) := by
      rw [pulse,OneSite.bitFlip]
      exact Star.switch_local ρ hn U
    exact (hx.smul_left _).sub_left (tap_local ρ b u j hj U)
  · change LocalOn ρ _ (field ρ)
    apply data_local
    intro p q he
    simp only [Star.sign,he 0 ((mem_zero _).mpr rfl)]
  change LocalOn ρ _ (trim ρ j)
  apply data_local
  intro p q he
  have hi : word ρ p j = word ρ q j :=
    he _ ((mem_succ _ _).mpr (Finset.mem_singleton_self _))
  by_cases hj : j.val=0
  · have hc := he 0 ((mem_zero _).mpr (by simp [central,hj]))
    simp only [Pi.sub_apply,correction,Star.sign,hc,bias,hi]
  simp [correction,hj,bias,hi]

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
