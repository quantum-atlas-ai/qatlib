/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.BinKernel
public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.BinTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Crossing the half-bin boundary despite the required phase accuracy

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


/-- The representative one turn above the negative dynamical phase gives exactly the
same kernel. -/
theorem represent (m : ℕ) (z : Fin m) (x : ℝ) :
    qpeKernel m (turns x) z = qpeKernel m (1+x/(2*Real.pi)) z := by
  rw [turns,Int.fract,sub_eq_add_neg,← Int.cast_neg,qpeKernel_int_add,add_comm]
  simpa using (qpeKernel_int_add m (x/(2*Real.pi)) z 1).symm

/-- Compare in radians multiplied by the grid size, avoiding any implicit phase convention. -/
theorem moved (hm : 4 ≤ m)
    (z : Fin m) (hz : (z.val:ℝ)/m=1/2) :
    (m:ℝ)*(2*Real.pi*((1+(-(time m β)*E)/(2*Real.pi))-z.val/(m:ℝ))) =
      Real.pi*(1-2*β) + (m:ℝ)*time m β*(1-E) := by
  have hh : 0 < (m:ℝ) := by positivity
  rw [hz,time,offset]
  field_simp
  ring

/-- Once the shift beats the margin on the true side, the true nearest bin is
strictly past the effective nearest-bin boundary. -/
theorem loss (hm : 4 ≤ m) (hp : 0 < β) (hb : β < 1/2) (hs : 8 ≤ m*β)
    (z : Fin m) (hz : (z.val:ℝ)/m=1/2)
    (hl : 16*β ≤ (m:ℝ)*time m β*(1-E)) (hu : (m:ℝ)*time m β*(1-E) ≤ 1) :
    ‖qpeKernel m (turns (-(time m β)*E)) z‖^2 ≤ cap β := by
  rw [represent]
  apply bound (by omega) z hp (by linarith only [hb]) hs
  · rw [moved hm z hz]
    linarith only [hl,mul_lt_mul_of_pos_right Real.pi_lt_four hp]
  rw [moved hm z hz]
  linarith only [hu,Real.pi_lt_four,mul_pos Real.pi_pos hp]

end TrueBin

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
