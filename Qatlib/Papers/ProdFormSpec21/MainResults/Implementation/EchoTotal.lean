/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoSums
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoPhysical
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.WeightedReal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact Hamiltonian, simple spectrum and cancellation on all basis states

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


/-- Combined contribution from all diagonal coordinates except the central field. -/
def offset (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) :=
  data (fun i => 1/2 - drop (word ρ i))

/-- The exact list of four operators used by one step. -/
theorem layers (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (ha : 0 < a) :
    labelledLayers (term ρ) (groups a) =
      [rotor ρ false + load ρ false,field ρ,rotor ρ true + load ρ true,field ρ + rest ρ] := by
  simp only [groups,labelled_cons,row_sum,edge_sum ρ ha,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero]
  rfl

/-- The spectator contributions add in the order in which they are encountered. -/
theorem offset_eq (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) :
    load ρ false + load ρ true + rest ρ = offset ρ := by
  simp only [load,rest,offset,← map_add]
  congr 1
  funext i
  simp only [Pi.add_apply,drop]
  ring

/-- Opposite central rotations cancel in the ordinary sum. -/
theorem opposite (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) : rotor ρ true = -rotor ρ false := by
  simp [rotor,half]

/-- The total of the actual ungrouped matrix list has precisely the stated energies. -/
theorem assembled (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (ha : 0 < a) :
    ((groups a).flatten.map (term ρ)).sum = data (level ρ) := by
  rw [← labelled_sum,layers ρ ha,opposite]
  simp only [List.sum_cons,List.sum_nil,add_zero]
  calc
    _ = field ρ + field ρ + (load ρ false + load ρ true + rest ρ) := by abel
    _ = data (level ρ) := by
      rw [offset_eq,field,offset,← map_add,← map_add]
      congr 1
      funext i
      simp only [Pi.add_apply,level,Star.sign]
      split <;> ring

/-- Simplicity and first-order cancellation at the target and every other line. -/
theorem all_cancel (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (ha : 0 < a) (i : Fin D) :
    Cancels (labelledLayers (term ρ) (groups a)) (basis D i) := by
  have hh := labelled_hermitian (op:=term ρ) (gs:=groups a) (fun w _ => (physical ρ w).1)
  have hs := labelled_symmetry (op:=term ρ) (gs:=groups a) (fun w _ => (physical ρ w).2.1)
  have he : Energies (labelledLayers (term ρ) (groups a)).sum (basis D) (level ρ) := by
    rw [labelled_sum,assembled ρ ha]
    exact spectrum _
  have hsep : ∃ d : ℝ, 0 < d ∧ EnergyGap (level ρ) {i} d := by
    let s := Finset.univ.erase i
    by_cases h : s.Nonempty
    · let d (j : Fin D) := |level ρ j-level ρ i|
      refine ⟨s.inf' h d, (Finset.lt_inf'_iff _).mpr ?_,?_⟩
      · intro j hj
        exact abs_pos.mpr (sub_ne_zero.mpr ((simple ρ).ne (Finset.mem_erase.mp hj).1))
      intro j hj k hk
      rw [Finset.mem_singleton] at hj hk
      subst j
      exact Finset.inf'_le d (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩)
    exact ⟨1,zero_lt_one,fun j _ k hk => (h ⟨k,Finset.mem_erase.mpr
      ⟨fun he => hk (Finset.mem_singleton.mpr he),Finset.mem_univ _⟩⟩).elim⟩
  obtain ⟨d,hd,hg⟩ := hsep
  exact real_cancels hh hs he hd hg

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
