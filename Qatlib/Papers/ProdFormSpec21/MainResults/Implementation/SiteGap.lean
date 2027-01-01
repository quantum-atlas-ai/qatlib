/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.SiteRotation
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.StrengthShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An eigenline gap is bounded by the strength at each individual qubit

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

variable {τ : Type*} {op : τ → Matrix (Fin D) (Fin D) ℂ}
variable {sites : τ → Finset (Fin (n+1))}
variable {us : List τ} {gs : List (List τ)} {J : ℝ}


/-- The gap controls the residual of any vector orthogonal to the selected line. -/
theorem lower (he : Energies F e u) (hg : 0 < gap) (hs : EnergyGap u {i} gap)
    (hv : ⟪e i,v⟫_ℂ = 0) : gap * ‖v‖ ≤ ‖act F v - (u i:ℂ) • v‖ := by
  have hh : ∀ l ∈ ({i} : Finset (Fin D))ᶜ, gap ≤ ‖(u l:ℂ)-(u i:ℂ)‖ := by
    intro l hl
    rw [← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs]
    exact hs i (Finset.mem_singleton_self _) l (Finset.mem_compl.mp hl)
  have ht := Diagonalizes.residual he hg hh v
  rw [region_complement,act_sub,act_one,region_action, Finset.sum_singleton,hv,
    zero_smul,sub_zero] at ht
  exact ht

/-- A local unitary with vanishing diagonal entry pays for the entire gap
in its commutator with the Hamiltonian. -/
theorem gap_le (he : Energies F e u) (hg : 0 < gap) (hs : EnergyGap u {i} gap)
    (hu : A ∈ unitaryGroup _ ℂ) (hv : ⟪e i,act A (e i)⟫_ℂ = 0) :
    gap ≤ ‖F*A-A*F‖ := by
  have h := lower he hg hs hv
  rw [act_unitary hu,e.orthonormal.1 i,mul_one] at h
  have hh := act_le (F*A-A*F) (e i)
  rw [act_sub,act_mul,act_mul,he i,map_smul,e.orthonormal.1 i,mul_one] at hh
  exact h.trans hh

/-- The commutator with a gate on j only charges terms incident to j. -/
theorem incident (σ : Fin D ≃ (Fin (n+1) → Bool)) (j : Fin (n+1))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U ∈ unitaryGroup _ ℂ)
    (hl : ∀ a ∈ us, LocalOn σ (sites a) (op a)) :
    let R := place σ j U
    ‖(us.map op).sum*R - R*(us.map op).sum‖ ≤ 2*strength op sites j us := by
  intro R
  have hn : ‖R‖ ≤ 1 := (bound σ j U).trans_eq (CStarRing.norm_of_mem_unitary hu)
  induction us with
  | nil => simp [strength]
  | cons a us ih =>
    have ha : ‖op a*R - R*op a‖ ≤ 2*contribution op sites a j := by
      unfold contribution
      split
      · refine (norm_sub_le _ _).trans ?_
        rw [two_mul]
        exact add_le_add
          ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hn))
          ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn))
      · rename_i h
        have hc : Commute (op a) R := by
          unfold R
          rw [site]
          exact hl a List.mem_cons_self j h _
        rw [hc.eq,sub_self,norm_zero,mul_zero]
    rw [List.map_cons,List.sum_cons,add_mul,mul_add,add_sub_add_comm,strength,mul_add]
    exact (norm_add_le _ _).trans
      (add_le_add ha (ih (fun b hb => hl b (List.mem_cons_of_mem a hb))))

/-- Every isolated eigenvalue of a qubit Hamiltonian is within twice
the local strength of a different eigenvalue, at any chosen site. -/
theorem site_gap (σ : Fin D ≃ (Fin (n+1) → Bool))
    (hl : ∀ a ∈ us, LocalOn σ (sites a) (op a))
    (he : Energies (us.map op).sum e u) (hg : 0 < gap) (hs : EnergyGap u {i} gap)
    (j : Fin (n+1)) : gap ≤ 2*strength op sites j us := by
  obtain ⟨U,hu,hx⟩ := orthogonal σ j (e i)
  have hv : place σ j U ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff',← map_star,← map_mul,mem_unitaryGroup_iff'.mp hu,map_one]
  exact (gap_le he hg hs hv hx).trans (incident σ j U hu hl)

end OneSite

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
