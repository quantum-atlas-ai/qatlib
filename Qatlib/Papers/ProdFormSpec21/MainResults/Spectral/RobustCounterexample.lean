/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RobustBias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Failure of the shift-only Appendix G estimate away from branch singularities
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

/-- At fixed time t in the regular small-angle branch
and arbitrarily many subdivisions, the Appendix G readout
has a strict bias. All true energy labels are unchanged, the
two input states are normalized, the denominator is positive
and both unmatched weights are at most the squared step.
This rules out the final shift-only order estimate. -/
theorem robust_counterexample (ht : 0 < t) (hp : 2*t < Real.pi/2) (hL : 0 < L) :
    let δ := t/L
    let U := productStep δ conjugateList ^ L
    HermitianLayers conjugateList ∧ ‖balanced 1‖ = 1 ∧ ‖balanced Complex.I‖ = 1 ∧
    Effective (productStep δ conjugateList) (conjugateGenerator δ) δ ∧
    Energies conjugateList.sum computational zEnergy ∧
    Energies (conjugateGenerator δ) (conjugateBasis δ) zEnergy ∧ EnergyGap zEnergy {0} 2 ∧
    (∀ i : Fin 2, 1-‖⟪computational i,conjugateBasis δ i⟫_ℂ‖^2 ≤ δ^2) ∧
    0 < 2*‖response U 1‖^2-1 ∧
    robustAngle (HamiltonianEvolution conjugateList.sum t) = (zEnergy 1-zEnergy 0)*t ∧
    0 < |robustAngle U - robustAngle (HamiltonianEvolution conjugateList.sum t)|/t := by
  intro δ U
  have hd : 0 < δ := by unfold δ;positivity
  have hd' : δ ≤ t := div_le_self ht.le (by exact_mod_cast hL : 1 ≤ (L:ℝ))
  have hx : δ < Real.pi := by linarith only [hd',hp,Real.pi_pos]
  obtain ⟨hf,hg⟩ := conjugate_effective hd hx
  have he : U = rotatedEvolution δ t := by
    unfold U
    rw [rotated_power,show (L:ℝ)*δ = t by unfold δ;field_simp]
  obtain ⟨ha,hb⟩ := robust_bias ht hp hd hd'
  rw [conjugate_layers.2,he]
  refine ⟨conjugate_layers.1,balanced_unit (by simp),
    balanced_unit Complex.norm_I,hf,z_energies,hg,z_energy_gap,
    robust_mismatch hd,ha,?_,div_pos (abs_pos.mpr (sub_ne_zero.mpr hb.ne')) ht⟩
  rw [reference_angle ht hp]
  norm_num [zEnergy]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
