/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Mixing
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.CoherenceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A fixed-time counterexample to the shift-only phase comparison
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

/-- The imaginary part of the unitary phase is the sine
of the signed angle. -/
theorem phase_im (x : ℝ) : (phase x).im = Real.sin x := by simp [phase,Complex.exp_im]

/-- The unmatched component contributes a strictly positive
imaginary part at fixed total time one. -/
theorem unmatched_phase (hδ : 0 < δ) (hπ : δ < Real.pi) :
    0 < (coherence pauliZ (conjugateGenerator δ) (computational 0) 1).im := by
  have he := (conjugate_effective hδ hπ).2
  rw [coherence_sum (z_energies 0) he,Fin.sum_univ_two]
  have h₁ : (1:ℝ)*(zEnergy 0-zEnergy 1) = 2 := by norm_num [zEnergy]
  have hp : 0 < Real.sin 2 :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith only [Real.pi_gt_three])
  rw [h₁,sub_self,mul_zero,show phase 0 = 1 by simp [phase],one_mul,
    Complex.add_im,Complex.ofReal_im,zero_add,Complex.mul_im,Complex.ofReal_im,
    mul_zero,zero_add,Complex.ofReal_re,phase_im]
  exact mul_pos hp (mixing_weight hδ hπ)

/-- At every positive segment count the actual three-pulse
product has exactly the original energy pair but a nonzero
phase defect on the first eigenstate. The comparison uses
fixed total time one, with no phase aliasing. -/
theorem zero_shift_phase (hL : 0 < L) :
    let δ := 1/(L:ℝ)
    Effective (productStep δ conjugateList) (conjugateGenerator δ) δ ∧
    Energies conjugateList.sum computational zEnergy ∧
    Energies (conjugateGenerator δ) (conjugateBasis δ) zEnergy ∧
    EnergyGap zEnergy {0} 2 ∧
    Complex.arg ⟪act (HamiltonianEvolution conjugateList.sum 1) (computational 0),
      act (productStep δ conjugateList ^ L) (computational 0)⟫_ℂ ≠ 0 := by
  intro δ
  have hd : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hL)
  have hp : δ < Real.pi := by linarith only [h₁,Real.pi_gt_three]
  have he : (L:ℝ)*δ = 1 := by unfold δ;field_simp
  obtain ⟨hf,hg⟩ := conjugate_effective hd hp
  rw [conjugate_layers.2]
  refine ⟨hf,z_energies,hg,z_energy_gap,?_⟩
  have hc := step_coherence hf pauliZ (computational 0) L
  rw [he] at hc
  rw [hc]
  exact fun h => (unmatched_phase hd hp).ne' (Complex.arg_eq_zero_iff.mp h).2

/-- Counterexample to the shift-only phase comparison (9).
At arbitrarily fine steps the principal effective energies
coincide with the true ones, so no multiplicative constant
can bound the measured phase by the matched shift alone. -/
theorem shift_only_counterexample (C : ℝ) (hε : 0 < ε) :
    ∃ (L : ℕ) (p : Fin 2 → ℝ), 0 < L ∧
      let δ := 1/(L:ℝ)
      δ < ε ∧ HermitianLayers conjugateList ∧
      Effective (productStep δ conjugateList) (conjugateGenerator δ) δ ∧
      Energies conjugateList.sum computational zEnergy ∧
      Energies (conjugateGenerator δ) (conjugateBasis δ) p ∧ p = zEnergy ∧
      EnergyGap zEnergy {0} 2 ∧
      C*|p 0-zEnergy 0| * 1 <
        |Complex.arg ⟪act (HamiltonianEvolution conjugateList.sum 1) (computational 0),
          act (productStep δ conjugateList ^ L) (computational 0)⟫_ℂ| := by
  obtain ⟨L,hL⟩ := exists_nat_gt (1/ε)
  have hn : 0 < (L:ℝ) := lt_trans (by positivity : 0 < 1/ε) hL
  have hp : 0 < L := by exact_mod_cast hn
  obtain ⟨hf,he,hg,hs,hx⟩ := zero_shift_phase hp
  refine ⟨L,zEnergy,hp,?_,conjugate_layers.1,hf,he,hg,rfl,hs,?_⟩
  · exact (div_lt_iff₀ hn).mpr (by linarith only [(div_lt_iff₀ hε).mp hL])
  rw [sub_self,abs_zero,mul_zero,zero_mul]
  exact abs_pos.mpr hx

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
