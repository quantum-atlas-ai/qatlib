/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoFactor
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoTotal
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoCommute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One exact product step on all qubits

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
open PhaseCircuit

/-- A bare field is inserted before the accumulated spectator evolution. -/
theorem field_step (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (δ : ℝ) :
    HamiltonianEvolution (rotor ρ false + load ρ false) δ * HamiltonianEvolution (field ρ) δ =
      HamiltonianEvolution (rotor ρ false) δ * HamiltonianEvolution (field ρ) δ *
        HamiltonianEvolution (load ρ false) δ := by
  have hc : Commute (load ρ false) (field ρ) := data_commute _ _
  rw [split_evolution (load_rotor ρ false false).symm,mul_assoc,
    (swap_evolution hc δ).eq,← mul_assoc]

/-- Exact splitting of the ordered four-layer product. This uses no expansion in time. -/
theorem step_eq (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (ha : 0 < a) (δ : ℝ) :
    productStep δ (labelledLayers (term ρ) (groups a)) =
      OneSite.place ρ 0 (productStep (δ/2) (echoList (a^3))) * HamiltonianEvolution (offset ρ) δ := by
  rw [layers ρ ha]
  simp only [productStep,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
  have hd (b : Bool) : Commute (load ρ b) (rest ρ) := data_commute _ _
  have hf (b : Bool) : Commute (load ρ b) (field ρ) := data_commute _ _
  have hc : Commute (load ρ false) (load ρ true) := data_commute _ _
  have hg : Commute (field ρ) (rest ρ) := data_commute _ _
  rw [field_step,append_layer _ hc (load_rotor ρ false true) (load_rotor ρ true true).symm,
    append_layer _ ((hd false).add_left (hd true)) ((hf false).add_left (hf true)) hg,offset_eq]
  exact congrArg (fun U => U * HamiltonianEvolution (offset ρ) δ) (central_eq ρ δ)

/-- Performing the exponentials of the ungrouped physical terms gives the same step. -/
theorem ungrouped (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (δ : ℝ) :
    productStep δ ((groups a).flatten.map (term ρ)) =
      productStep δ (labelledLayers (term ρ) (groups a)) := by
  suffices hall : ∀ gs : List (List (Tag a)), (∀ g ∈ gs, CommutingTerms (term ρ) g) →
      productStep δ (gs.flatten.map (term ρ)) = productStep δ (labelledLayers (term ρ) gs) from
    hall _ (internal ρ)
  intro gs h
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatten_cons,List.map_append,labelled_cons]
    have step (xs ys : List (Matrix (Fin D) (Fin D) ℂ)) :
        productStep δ (xs ++ ys) = productStep δ xs * productStep δ ys := by
      simp only [productStep,List.map_append,List.prod_append]
    rw [step,commuting_exponential (h g List.mem_cons_self),
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    rfl

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
