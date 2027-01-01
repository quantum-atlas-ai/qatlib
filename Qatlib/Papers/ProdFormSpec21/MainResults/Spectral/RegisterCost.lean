/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Compiled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The layer-depth hypothesis behind the scaling in equation (40)
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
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
variable {xs ys : List (Matrix (Fin D) (Fin D) ℂ)}
open Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PhaseEstimation
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.LocalMachine.LocalTransport


/-- The precise gate count of the compiled QPE program
with m Fourier labels, L segments per query and r controlled
exponentials per segment. -/
def phaseCost (m L r : ℕ) := 2*(m-1)+2+(m-1)*(L*r)

/-- The normalized cost scale printed in (40). -/
def depthScale (N : ℕ) (t ε gap : ℝ) :=
  Real.sqrt ((N:ℝ)^3*t^3/ε^3)*max 1 (1/gap)

/-- Equation (40) charges the unrounded step scale times
the inverse resolution and a square-root size factor. -/
theorem depth_factor (N : ℕ) (t gap : ℝ) (hε : 0 < ε) :
    depthScale N t ε gap = Real.sqrt N*stepsScale N t ε gap/ε := by
  have hh : ((N:ℝ)^3*t^3/ε^3) = (N:ℝ)*(N:ℝ)^2*ε⁻¹^2*(t^3/ε) := by
    field_simp
  rw [depthScale,stepsScale,hh,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),Real.sqrt_sq (by positivity)]
  ring

/-- Exact upper bound including rounding for arbitrary
layer lists, with no assumption on their compilation cost. -/
theorem phase_cost_le {N : ℕ} {K : ℝ} (hm : 0 < m)
    (hl : (L:ℝ) < phaseTarget N K t ε gap + 1) (r : ℕ) :
    (phaseCost m L r:ℝ) ≤ m*(2+(phaseTarget N K t ε gap+1)*r) := by
  have ha : 2*(m-1)+2 = 2*m := by omega
  have hb : ((m-1:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.sub_le m 1
  rw [phaseCost,ha]
  push_cast
  refine (add_le_add (le_refl _) (mul_le_mul hb
    (mul_le_mul_of_nonneg_right hl.le (by positivity)) (by positivity)
    (Nat.cast_nonneg m))).trans_eq ?_
  ring

/-- If one pass costs at most R times the square root of the
system size, the explicit gate count has the scale printed in
(40). The hypotheses also exhibit the grid constant and the
fine-resolution regime where rounding can be absorbed. -/
theorem depth_bound {N r : ℕ} {K C R : ℝ} (hn : 0 < N) (hk : 0 < K)
    (hε : 0 < ε) (hm : 0 < m) (hc : (m:ℝ)*ε ≤ C)
    (hs : 1 ≤ stepsScale N t ε gap) (hr : (r:ℝ) ≤ R*Real.sqrt N)
    (hl : (L:ℝ) < phaseTarget N K t ε gap + 1) :
    (phaseCost m L r:ℝ) ≤ (2+(10*K+1)*R)*C*depthScale N t ε gap := by
  let s := stepsScale N t ε gap
  have hs₀ : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hr₀ : 0 ≤ R := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg r).trans hr)
    (by positivity)
  have hw : 1 ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  have hb : phaseTarget N K t ε gap+1 ≤ (10*K+1)*s := by
    unfold phaseTarget s
    linarith only [hs]
  have h₁ : 2 ≤ 2*(s*Real.sqrt N) := by
    simpa using mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le
      (show 1 ≤ s from hs) hw) (by norm_num : (0:ℝ) ≤ 2)
  have h₂ := mul_le_mul hb hr (Nat.cast_nonneg r) (by positivity)
  refine (phase_cost_le hm hl r).trans ?_
  rw [depth_factor N t gap hε]
  calc
    _ ≤ (m:ℝ)*(2*(s*Real.sqrt N)+(10*K+1)*s*(R*Real.sqrt N)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (Nat.cast_nonneg m)
    _ = (2+(10*K+1)*R)*((m:ℝ)*ε)*(Real.sqrt N*s/ε) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
      (by positivity)) (by positivity)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
