/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.GeneralBorn
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.EchoEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An upper bound on the exact QPE mass beyond half a bin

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


/-- Normalize scalar exponentials to the phase convention used by the circuit. -/
theorem wave (t : ℝ) :
    Complex.exp (2*Real.pi*Complex.I*t) = phase (2*Real.pi*t) := by
  unfold phase
  congr 1
  push_cast
  ring

/-- Any bin kernel has norm at most one, including exact grid points. -/
theorem contraction (hm : 0 < m) (φ : ℝ) (z : Fin m) : ‖qpeKernel m φ z‖ ≤ 1 := by
  rw [(offgrid_phase_kernel_formula m φ z hm).2.1,norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  have he (x : Fin m) :
      ‖Complex.exp (2*Real.pi*Complex.I*((x.val:ℝ)*(φ-(z.val:ℝ)/(m:ℝ))))‖=1 := by
    rw [← Complex.ofReal_div,← Complex.ofReal_sub,← Complex.ofReal_mul (x.val:ℝ),wave,phase_norm]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact (inv_mul_cancel₀ (by positivity : (m:ℝ) ≠ 0)).le

/-- A fixed offset past half a bin gives a strictly smaller kernel bound.
The denominator is controlled using a cubic chord remainder. -/
theorem denominator (hb : 0 < β) (hm : 8 ≤ (m:ℝ)*β)
    (hp : Real.pi*(1+2*β) ≤ (m:ℝ)*x) (hu : (m:ℝ)*x ≤ 8) (hn : 0 < m)
    (hβ : β ≤ 1) : Real.pi*(1+β) ≤ (m:ℝ)*‖phase x-1‖ := by
  have hm' : 0 < (m:ℝ) := by positivity
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right ((by positivity :
    0 ≤ Real.pi*(1+2*β)).trans hp) hm'
  have he : x ≤ β := le_of_mul_le_mul_left (hu.trans hm) hm'
  have hs : x^2 ≤ β := (pow_le_of_le_one hx (he.trans hβ) (by decide : 2 ≠ 0)).trans he
  have ht := mul_le_mul hu hs (sq_nonneg _) (by norm_num)
  have hc := chord_cubic x
  rw [abs_of_nonneg hx] at hc
  linarith only [ht,hp,mul_le_mul_of_nonneg_left hc hm'.le,
    mul_lt_mul_of_pos_right Real.pi_gt_three hb,hb]

/-- A convenient strict upper bound on the probability at the displaced label. -/
def cap (β : ℝ) := (2/(Real.pi*(1+β)))^2

/-- The bound is strictly lower than the standard nearest-bin guarantee. -/
theorem cap_lt (h : 0 < β) : cap β < 4/Real.pi^2 := by
  rw [cap,← show (2/Real.pi)^2 = 4/Real.pi^2 by ring]
  apply pow_lt_pow_left₀ _ (by positivity) (by decide : 2 ≠ 0)
  exact div_lt_div_of_pos_left (by norm_num) Real.pi_pos (by nlinarith [Real.pi_pos])

/-- The exact kernel law, with the natural integer representative of the phase. -/
theorem bound (hm : 0 < m) (z : Fin m) (hb : 0 < β) (hβ : β ≤ 1) (hs : 8 ≤ m*β)
    (hp : Real.pi*(1+2*β) ≤ (m:ℝ)*(2*Real.pi*(φ-z.val/(m:ℝ))))
    (hu : (m:ℝ)*(2*Real.pi*(φ-z.val/(m:ℝ))) ≤ 8) :
    ‖qpeKernel m φ z‖^2 ≤ cap β := by
  have hh := congrArg norm (qpeKernel_geometric_identity m φ z hm)
  rw [← Complex.ofReal_div,← Complex.ofReal_sub,← Complex.ofReal_mul (m:ℝ),wave,wave,
    norm_mul,norm_mul,Complex.norm_natCast] at hh
  have hz := (le_of_eq hh).trans (norm_sub_le _ _)
  rw [phase_norm,norm_one] at hz
  unfold cap
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [le_div_iff₀ (by positivity)]
  linarith only [hz,mul_le_mul_of_nonneg_left (denominator hb hs hp hu hm hβ)
    (norm_nonneg (qpeKernel m φ z))]

end TrueBin

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
