/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.GeneralSteps
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RegisterCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Gate count of the ordinary comparison at the start of page seven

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


namespace GeneralQPE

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


/-- An order-one target phase absorbs the added segment from rounding. -/
theorem rounded (hn : 1 ≤ K*N*t) (hε : 0 < ε) (he : ε ≤ t) :
    1 ≤ scale N K t ε := by
  have ht := hε.trans_le he
  rw [scale,le_div_iff₀ hε]
  linarith only [mul_le_mul_of_nonneg_right hn ht.le,he]

/-- The physical energy and the layer norm supply the phase-size condition. -/
theorem phase_size (hl : LinearSize xs N K) (he : Energies xs.sum e u) (ht : 0 < t)
    (hi : 1 ≤ |u i| * t) : 1 ≤ K*N*t := by
  have hh := (he.bounded i).trans ((mass_bound xs).trans hl.1)
  exact hi.trans (mul_le_mul_of_nonneg_right hh ht.le)

/-- Serial charging of all m−1 queries, every controlled layer and the threshold logic.
Fourier transforms and threshold flips are counted as in the compiled circuit. -/
theorem count {r : ℕ} (hn : 0 < N)
    (hε : 0 < ε) (hL : (L:ℝ) < 10*scale N K t ε+1)
    (hm : 0 < m) (hw : (m:ℝ)*ε ≤ C) (hs : (r:ℝ) ≤ R*N)
    (hb : 1 ≤ scale N K t ε) :
    (phaseCost m L r:ℝ) ≤ (2+11*R)*C*K*(N:ℝ)^2*t^2/ε^2 := by
  let X := scale N K t ε
  have hx : 1 ≤ X := hb
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hu : (L:ℝ) ≤ 11*X := by change (L:ℝ) < 10*X+1 at hL; linarith
  have hc : (L:ℝ)*r ≤ 11*X*(R*N) :=
    mul_le_mul hu hs (by positivity) (by linarith)
  have hg : 2 + (L:ℝ)*r ≤ (2+11*R)*X*N := by
    linarith only [hc,one_le_mul_of_one_le_of_one_le hx hp]
  have he : 2*(m-1)+2=2*m := by omega
  have hh : (((m-1:ℕ):ℝ)) ≤ m := Nat.cast_le.mpr (Nat.sub_le _ _)
  rw [phaseCost,he]
  push_cast
  calc
    _ ≤ (m:ℝ)*(2+L*(r:ℝ)) := by
      linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (L:ℝ)*r by positivity)]
    _ ≤ (C/ε)*((2+11*R)*X*N) :=
      mul_le_mul ((le_div_iff₀ hε).mpr hw) hg (by positivity)
        (div_nonneg ((by positivity : 0 ≤ (m:ℝ)*ε).trans hw) hε.le)
    _ = _ := by unfold X scale;ring

end GeneralQPE

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
