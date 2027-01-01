/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Collecting spectator evolutions without permuting central rotations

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

/-- A commuting sum implements the product of the individual evolutions. -/
theorem split_evolution (h : Commute A B) (δ : ℝ) :
    HamiltonianEvolution (A+B) δ = HamiltonianEvolution A δ * HamiltonianEvolution B δ := by
  unfold HamiltonianEvolution
  rw [smul_add,Matrix.exp_add_of_commute]
  exact (h.smul_left _).smul_right _

/-- Evolved commuting terms still commute. -/
theorem swap_evolution (h : Commute A B) (δ : ℝ) :
    Commute (HamiltonianEvolution A δ) (HamiltonianEvolution B δ) := by
  show _ * _ = _ * _
  rw [← split_evolution h,add_comm,split_evolution h.symm]

/-- Append the next layer while retaining the whole spectator contribution on the right. -/
theorem append_layer (U : Matrix (Fin D) (Fin D) ℂ)
    (hbg : Commute B G) (hba : Commute B A) (hag : Commute A G) (δ : ℝ) :
    U * HamiltonianEvolution B δ * HamiltonianEvolution (A+G) δ =
      (U * HamiltonianEvolution A δ) * HamiltonianEvolution (B+G) δ := by
  rw [split_evolution hag,split_evolution hbg,← mul_assoc,mul_assoc U,
    (swap_evolution hba δ).eq,← mul_assoc,← mul_assoc]

/-- The spectator term of either triple layer commutes with either central rotation. -/
theorem load_rotor (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (b c : Bool) :
    Commute (load ρ b) (rotor ρ c) :=
  (centre_commute ρ (fun x => -bank b x) pauliX).smul_right _

/-- The exact rotation product in the physical labelling, excluding spectator shifts. -/
def central_step (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (δ : ℝ) :=
  HamiltonianEvolution (rotor ρ false) δ * HamiltonianEvolution (field ρ) δ *
    HamiltonianEvolution (rotor ρ true) δ * HamiltonianEvolution (field ρ) δ

/-- The physical central product is the embedding of the one-qubit echo at half duration. -/
theorem central_eq (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (δ : ℝ) :
    central_step ρ δ = OneSite.place ρ 0 (productStep (δ/2) (echoList (a^3))) := by
  rw [central_step,field_eq,rotor,rotor,echo_step]
  simp only [map_mul,OneSite.evolution,scale_pulse,Nat.cast_pow,pulse]
  have h₁ : δ*((a:ℝ)^3*half false) = (a:ℝ)^3*(δ/2) := by simp [half]; ring
  have h₂ : δ*((a:ℝ)^3*half true) = -((a:ℝ)^3*(δ/2)) := by simp [half]; ring
  rw [h₁,h₂,show δ*((1:ℝ)/4)=δ/2/2 by ring]

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
