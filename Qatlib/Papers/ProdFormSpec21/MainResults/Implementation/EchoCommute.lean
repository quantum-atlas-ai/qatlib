/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoRows
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoLocal
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.LayerRefinement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Commuting banks and consistency with the support relation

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


/-- All drives commute even across banks, since they use the same central axis. -/
theorem drives (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (b c : Bool) (u v : Triple a) :
    Commute (drive ρ b u) (drive ρ c v) := by
  have hd (b : Bool) (p : Triple a) :
      Commute (data fun i => tap b p (word ρ i)) (pulse ρ) :=
    centre_commute ρ (tap b p) _
  exact (((Commute.refl _).smul_right _).sub_right (hd c v).symm).smul_left _
    |>.sub_left (((hd b u).smul_right _).sub_right (data_commute _ _))

/-- Each of the four groups is a commuting list of physical terms. -/
theorem internal (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) :
    ∀ g ∈ groups a, CommutingTerms (term ρ) g := by
  have hr (b : Bool) : CommutingTerms (term ρ) (row a b) := by
    intro w hw z hz
    obtain ⟨u,rfl⟩ := in_row.mp hw
    obtain ⟨v,rfl⟩ := in_row.mp hz
    exact drives ρ b b u v
  intro g hg
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · exact hr _
  · intro w hw z hz
    rw [List.mem_singleton.mp hw,List.mem_singleton.mp hz]
  · exact hr _
  intro w hw z hz
  obtain ⟨j,rfl⟩ := in_edge.mp hw
  obtain ⟨l,rfl⟩ := in_edge.mp hz
  exact data_commute _ _

/-- A term missing the centre commutes with the entire Hamiltonian term by term. -/
theorem spectator (ρ : Fin D ≃ (Fin (size a + 1) → Bool))
    {w : Tag a} (h : 0 ∉ wires w) (z : Tag a) : Commute (term ρ w) (term ρ z) := by
  rcases w with (⟨b,p⟩|(_|j))
  · exact False.elim (h ((mem_zero _).mpr rfl))
  · exact False.elim (h ((mem_zero _).mpr rfl))
  rcases z with (⟨b,u⟩|(_|k))
  · have hc := local_term ρ _ 0 h (reindex finTwoEquiv finTwoEquiv pauliX)
    rw [← OneSite.site] at hc
    exact (hc.smul_right _).sub_right (data_commute _ _)
  · exact data_commute _ _
  exact data_commute _ _

/-- Disjointness of the advertised supports is sufficient for commutation. -/
theorem support_ok (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (ws : List (Tag a)) :
    Supported (term ρ) wires ws := by
  refine ⟨fun w _ _ => populated w,?_⟩
  intro w _ z _ h
  by_cases hw : 0 ∈ wires w
  · exact (spectator ρ (Finset.disjoint_left.mp h hw) _).symm
  exact spectator ρ hw z

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
