/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.GeneralMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A target strictly inside its own nearest Fourier bin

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


namespace TrueBin

open PhaseCircuit
variable {U V P Q : Matrix (Fin D) (Fin D) ℂ}
variable {p q a b : ℂ} {w : EuclideanSpace ℂ (Fin D)}
variable {f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {r : Fin D → ℝ} {z : ℝ} {xs : List (Matrix (Fin D) (Fin D) ℂ)}
open Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PhaseEstimation
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Concepts.SpectralFilter.PhaseReadout
variable {K C R : ℝ}
open Filter
variable {c d β φ : ℝ} {h₀ : ℕ}


/-- Displacement of the true phase from the middle of the grid, in turns. -/
def offset (m : ℕ) (β : ℝ) := (1/2-β)/m

/-- Physical time at which energy one gives the displaced phase. -/
def time (m : ℕ) (β : ℝ) := 2*Real.pi*(1/2-offset m β)

/-- The readout window lies strictly on one side of the half-bin boundary. -/
theorem offset_range (hm : 4 ≤ m) (hp : 0 < β) (hb : β < 1/2) :
    0 < offset m β ∧ offset m β < 1/(2*(m:ℝ)) ∧ offset m β < 1/8 := by
  have hh : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 < (m:ℝ) := by positivity
  have hu : offset m β < 1/(2*(m:ℝ)) := by
    unfold offset
    field_simp
    linarith
  refine ⟨div_pos (sub_pos.mpr hb) hn,hu,hu.trans_le ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The time is bounded above and below independently of precision. -/
theorem time_bounds (hm : 4 ≤ m) (hp : 0 < β) (hb : β < 1/2) :
    1 ≤ time m β ∧ time m β ≤ 4 := by
  obtain ⟨h₁,_,h₂⟩ := offset_range hm hp hb
  unfold time
  have ha := mul_lt_mul_of_pos_left h₂ Real.pi_pos
  have hh := mul_pos Real.pi_pos h₁
  constructor <;> linarith only [ha,hh,Real.pi_gt_three,Real.pi_lt_four]

/-- The middle bin is at strictly less than half a mesh from the true phase. -/
theorem nearest (hm : 4 ≤ m) (hp : 0 < β) (hb : β < 1/2)
    (z : Fin m) (hz : (z.val:ℝ)/m=1/2) :
    bhmt11CircleDist ((z.val:ℝ)/m) (turns (-(time m β))) < 1/(2*(m:ℝ)) := by
  obtain ⟨ha,hu,hv⟩ := offset_range hm hp hb
  have he : turns (-(time m β)) = 1/2+offset m β := by
    have hj : -(time m β)/(2*Real.pi) + 1 = 1/2+offset m β := by
      unfold time
      field_simp
      ring
    rw [turns,← Int.fract_add_one (_/(2*Real.pi)),hj]
    exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
  refine lt_of_le_of_lt (bhmt_phase_estimation_theorem11_distance_le _ _ 0) ?_
  rw [he,hz,Int.cast_zero,zero_add,add_sub_cancel_left,abs_of_pos ha]
  exact hu

end TrueBin

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
