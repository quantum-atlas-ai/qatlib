/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.CouplingRange
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Green
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Displacement
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The marked Fourier chart as an isometry into the vertex space

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

open Matrix
open Qatlib.Foundations.PureStateMath.BornBridge

/-- Real spectral amplitudes with the fixed Fourier phases of the marked ket.
The output is in the ordinary complex vertex basis. -/
def synthesis (w : V n d) (f : V n d → ℝ) : QState (V n d) :=
  modes n d *ᵥ fun m => (f m : ℂ) * conj (wave m w)

/-- Recover every coefficient of a synthesized state by an actual inner product. -/
theorem synthesis_mode (w : V n d) (f : V n d → ℝ) (m : V n d) :
    Inner (mode m) (synthesis w f) = (f m : ℂ) * conj (wave m w) := by
  have hu : (modes n d)ᴴ * modes n d = 1 := mem_unitaryGroup_iff'.mp (modes_unitary n d)
  change ((modes n d)ᴴ *ᵥ synthesis w f) m = _
  rw [synthesis,mulVec_mulVec,hu,one_mulVec]

/-- The amplitude at the marked site is the sum of the coefficients
divided by the square root of the volume. -/
theorem synthesis_mark (w : V n d) (f : V n d → ℝ) :
    synthesis w f w = (Real.sqrt ((n:ℝ)^d) : ℂ)⁻¹ * ∑ m, (f m : ℂ) := by
  change ∑ m, mode m w * ((f m : ℂ) * conj (wave m w)) = _
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have hu : wave m w * conj (wave m w) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,wave_unit]
    norm_num
  rw [mode_apply,mul_assoc,mul_left_comm (wave m w),hu,mul_one]

/-- The Fourier chart preserves differences. -/
theorem synthesis_sub (w : V n d) (f g : V n d → ℝ) :
    synthesis w f - synthesis w g = synthesis w (fun m => f m - g m) := by
  unfold synthesis
  rw [← mulVec_sub]
  congr 1
  funext m
  simp only [Pi.sub_apply,Complex.ofReal_sub,sub_mul]

/-- The chart transports the real Euclidean squared length exactly. -/
theorem synthesis_norm_sq (w : V n d) (f : V n d → ℝ) :
    ‖toEuclidean_fromVec (synthesis w f)‖ ^ 2 = ∑ m, f m ^ 2 := by
  rw [norm_toEuclidean_fromVec_sq,← parseval_real (modes_unitary n d)]
  refine sum_congr rfl fun m _ => ?_
  change ‖Inner (mode m) (synthesis w f)‖ ^ 2 = _
  rw [synthesis_mode,norm_mul,RCLike.norm_conj,wave_unit,mul_one,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- A pointwise profile bound controls the true state norm with no volume loss. -/
theorem synthesis_bound (w : V n d) (f : V n d → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ m, |f m| ≤ B*profile m y) :
    ‖toEuclidean_fromVec (synthesis w f)‖ ≤ B := by
  apply (sq_le_sq₀ (norm_nonneg _) hb).mp
  rw [synthesis_norm_sq]
  calc
    _ ≤ ∑ m, B^2 * profile m y ^ 2 := by
      refine sum_le_sum fun m _ => ?_
      rw [← sq_abs,← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h m) 2
    _ = _ := by rw [← mul_sum,profile_sum_sq,mul_one]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
