/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.ReadoutTypo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A linear amplitude discrepancy cannot be absorbed into the claimed remainder

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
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


namespace Readout

open PhaseCircuit
variable {U V P Q : Matrix (Fin D) (Fin D) ℂ}
variable {p q a b : ℂ} {w : EuclideanSpace ℂ (Fin D)}
variable {f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {r : Fin D → ℝ} {z : ℝ} {xs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {α β γ η ξ : ℂ}
variable {v₀ v₁ w₀ w₁ r₀ r₁ : EuclideanSpace ℂ (Fin D)}
variable {j k₀ k₁ : Fin D}
open Filter

/-- The complex error is at least half the square root of either unmatched weight. -/
theorem amplitude_lower (hδ : 0 < δ) (hd : δ < Real.pi) (hL : (L:ℝ)*δ = Real.pi) :
    Real.sin δ/2 ≤
      ‖expansionAtPi δ (printedFirst δ)-response (productStep δ conjugateList ^ L) Complex.I‖ := by
  rw [(comparison hδ hd hL).2]
  have hh := Complex.re_le_norm ((Real.sin δ:ℂ)*(1+Complex.I)/2)
  simpa [-Complex.ofReal_sin] using hh

/-- Any proposed constant in the O(f) remainder fails throughout a fine enough
integer mesh tail, even at one fixed positive time and with both energy shifts zero. -/
theorem fails (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℕ in Filter.atTop, let δ := Real.pi/L
      Effective (productStep δ conjugateList) (conjugateGenerator δ) δ ∧
      Energies (conjugateGenerator δ) (conjugateBasis δ) zEnergy ∧
      (∀ i : Fin 2, computational i =
        ((Real.sqrt (1-Real.sin δ^2):ℝ):ℂ) • conjugateBasis δ i +
        ((Real.sqrt (Real.sin δ^2):ℝ):ℂ) • companion δ i) ∧
      C*(2*Real.sin δ^2) <
        ‖expansionAtPi δ (printedFirst δ)-response (productStep δ conjugateList ^ L) Complex.I‖ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4*C*Real.pi)
  filter_upwards [Filter.eventually_ge_atTop n,Filter.eventually_ge_atTop 3] with L hx hL
  let δ := Real.pi/L
  have hl : (3:ℝ) ≤ L := by exact_mod_cast hL
  have hp : 0 < (L:ℝ) := by positivity
  have hd : 0 < δ := by unfold δ;positivity
  have hu : δ < Real.pi/2 := div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hπ : δ < Real.pi := by linarith [Real.pi_pos]
  have he : (L:ℝ)*δ = Real.pi := mul_div_cancel₀ _ hp.ne'
  have hs := Real.sin_pos_of_pos_of_lt_pi hd hπ
  have hc := Real.cos_pos_of_mem_Ioo (show δ ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hu⟩)
  have hb : 4*C*δ < 1 := by
    unfold δ
    rw [← mul_div_assoc,div_lt_one hp]
    exact hn.trans_le (Nat.cast_le.mpr hx)
  have hh : 4*C*Real.sin δ < 1 :=
    (mul_le_mul_of_nonneg_left (Real.sin_le hd.le) (by positivity)).trans_lt hb
  obtain ⟨ha,hb'⟩ := conjugate_effective hd hπ
  dsimp only
  refine ⟨ha,hb',fun i => ?_,lt_of_lt_of_le ?_ (amplitude_lower hd hπ he)⟩
  · change computational i =
      ((Real.sqrt (1-Real.sin δ^2):ℝ):ℂ) • conjugateBasis δ i +
      ((Real.sqrt (Real.sin δ^2):ℝ):ℂ) • companion δ i
    rw [show 1-Real.sin δ^2=Real.cos δ^2 by linarith [Real.sin_sq_add_cos_sq δ],
      Real.sqrt_sq hs.le,Real.sqrt_sq hc.le]
    exact (resolved δ i).2.2
  change C*(2*Real.sin δ^2) < Real.sin δ/2
  linarith only [mul_lt_mul_of_pos_right hh hs]

end Readout

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
