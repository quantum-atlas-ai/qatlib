/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.EchoEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A sharp quantifier boundary for normalization by operator norm alone
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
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
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- Bounded norm of the sum and bounded individual terms do not
suffice for a decomposition-independent version of (19). For each
proposed coefficient one fixed real one-site list, with a simple
level and leading cancellation, violates the coefficient for all
sufficiently small positive steps. This boundary does not dispute
the estimate with controlled interaction strength. -/
theorem sum_norm_insufficient (C : ℝ) (hC : 0 ≤ C) :
    ∃ m : ℕ, HermitianLayers (echoList m) ∧ (echoList m).sum = pauliZ ∧
      ‖(echoList m).sum‖ = 1 ∧
      (∀ F ∈ echoList m, F.IsSymm) ∧ (∀ F ∈ echoList m, ‖F‖ ≤ 1) ∧
      Energies (echoList m).sum computational zEnergy ∧ EnergyGap zEnergy {0} 2 ∧
      Cancels (echoList m) (computational 0) ∧
      ∃ η > (0:ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ η →
        (∃ H, Effective (productStep δ (echoList m)) H δ) ∧
        ∀ H, ∀ he : Effective (productStep δ (echoList m)) H δ,
          ∀ j : Fin 2, C*δ^2 < |he.1.eigenvalues j-zEnergy 0| := by
  obtain ⟨m,hm⟩ := exists_nat_gt (8*(C+3))
  have h₀ : (1:ℝ) ≤ m := by linarith only [hm,hC]
  have h₁ : 0 < (m:ℝ) := zero_lt_one.trans_le h₀
  have h₂ : C < (m:ℝ)^2/8-3 := by
    linarith only [hm,le_self_pow₀ h₀ (by decide : 2 ≠ 0)]
  obtain ⟨hl,hs,hn⟩ := echo_layers m
  refine ⟨m,hl,echo_sum m,?_,hs,hn,?_,z_energy_gap,echo_cancels m,1/m,by positivity,?_⟩
  · rw [echo_sum,CStarRing.norm_of_mem_unitary QubitPauli.pauliZ_unitary]
  · rw [echo_sum]
    exact z_energies
  intro δ hδ hη
  have hr := (le_div_iff₀' h₁).mp hη
  exact ⟨effective_exists (product_step_unitary δ _ hl) hδ,
    fun H he j => (mul_lt_mul_of_pos_right h₂ (sq_pos_of_pos hδ)).trans_le
      (echo_energy hδ hr he j)⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
