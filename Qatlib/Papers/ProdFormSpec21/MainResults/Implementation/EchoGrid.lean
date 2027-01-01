/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoFailure
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Binary
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.RegisterCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Step and rounding scales with a unit target phase and binary resolution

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
open Filter
variable {C c : ℝ}


/-- Resolution used with physical evolution time one. -/
def resolution (a : ℕ) := 1/(a:ℝ)^4

/-- Choosing powers of two gives exactly four precision bits per exponent. -/
theorem binary (n : ℕ) : resolution (2^n) = 1/(2:ℝ)^(4*n) := by
  unfold resolution
  push_cast
  rw [Nat.mul_comm 4,pow_mul]

/-- At the stated gap, the proposed count (39) is just a quartic scale in a. -/
theorem segments_eq (ha : 0 < a) :
    stepsScale (count a) 1 (resolution a) (spacing (size a)) = 4*(count a:ℝ)^2*a^2 := by
  have hh : 1 ≤ 4*(count a:ℝ) := by linarith [(count_bounds ha).2.2]
  rw [stepsScale,resolution,one_pow,one_div_one_div,inverse_gap,max_eq_right hh,
    show (a:ℝ)^4=((a:ℝ)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  ring

/-- The proposed short-step scale (38) is reciprocal to this count. -/
theorem duration_eq (ha : 0 < a) :
    stepSizeScale (count a) 1 (resolution a) (spacing (size a)) = 1/(4*(count a:ℝ)^2*a^2) := by
  have hh : 1 ≤ 4*(count a:ℝ) := by linarith [(count_bounds ha).2.2]
  have hn : 0 < (count a:ℝ) := zero_lt_one.trans_le (count_bounds ha).2.2
  have ht : 1/(4*(count a:ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hx : Real.sqrt (resolution a) = 1/(a:ℝ)^2 := by
    rw [resolution,Real.sqrt_div zero_le_one,Real.sqrt_one,
      show (a:ℝ)^4=((a:ℝ)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  rw [stepSizeScale,div_one,hx,gap_eq,min_eq_right ht]
  field_simp

/-- Any fixed multiple of the proposed step scale is eventually inside the regime
where the exact full product has a lower bound on the bias. -/
theorem duration_small (c : ℝ) :
    ∀ᶠ a : ℕ in atTop, ∀ δ : ℝ,
      δ ≤ c*stepSizeScale (count a) 1 (resolution a) (spacing (size a)) →
      (a:ℝ)^3*δ ≤ 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt c
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1] with a hx ha
  intro δ hδ
  rw [duration_eq ha] at hδ
  have hu : c ≤ a := hn.le.trans (Nat.cast_le.mpr hx)
  have ht : 0 < (a:ℝ) := by positivity
  have hh : 0 < (count a:ℝ) := ht.trans_le (count_bounds ha).1
  refine (mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ (a:ℝ)^3)).trans ?_
  rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (a:ℝ)^3),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le (count_bounds ha).1 2) (sq_nonneg (a:ℝ)),
    show 0 ≤ (a:ℝ)^4 by positivity]

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
