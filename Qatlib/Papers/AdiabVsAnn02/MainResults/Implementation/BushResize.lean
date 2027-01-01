/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushEdgeWeights
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite translated spin with a mesh matched to the physical chain

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}

/-- Number of links in the longer spin. The extra integer ensures a
nontrivial comparison even before the asymptotic estimates apply. -/
def long (n : ℕ) := ⌊(2*width)^2/core n^4⌋₊+1

/-- Dimensionless radius in units of the physical mesh. -/
def spanRatio (n : ℕ) := Hermite.radius (long n)*Oscillator.mesh n

/-- The mesh ratio differs from one only at fourth order. -/
def stepRatio (n : ℕ) := spacing (long n) width/Oscillator.mesh n

/-- The comparison interval has at least one edge. -/
theorem long_pos (n : ℕ) : 1 ≤ long n := Nat.succ_pos _

/-- Exact area of the dimensionless radius. -/
theorem ratio_sq (n : ℕ) : spanRatio n^2 = N (long n)*core n^4 := by
  rw [spanRatio,mul_pow,radius_sq,Oscillator.mesh]
  ring

/-- Cost of rounding to the next comparison spin. -/
theorem rounding (n : ℕ) :
    (2*width)^2 ≤ N (long n)*core n^4 ∧
      N (long n)*core n^4 ≤ (2*width)^2+2*core n^4 := by
  let x := (2*width)^2/core n^4
  have hp := pow_pos (core_pos n) 4
  have hx : 0 ≤ x := div_nonneg (sq_nonneg _) hp.le
  have ht := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one x)
  have hu := (le_div_iff₀ hp).mp (Nat.floor_le hx)
  change (_ : ℝ) ≤ N (⌊x⌋₊+1)*_ ∧ N (⌊x⌋₊+1)*_ ≤ _
  rw [N,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith only [ht,hu,hp]

/-- The larger length diverges at least as fast as the physical one. -/
theorem long_top : Tendsto long atTop atTop := by
  have hw := width_pos
  have hp : 0 < (2*width)^2 := by positivity
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [core_limit.eventually (gt_mem_nhds hp)] with n hn
  have he : N n*core n^4 = core n := by rw [show (4:ℕ) = 3+1 from rfl,pow_succ,← mul_assoc,
    core_cube,one_mul]
  have ht : N n ≤ N (long n) := le_of_mul_le_mul_right
    ((he.trans_le hn.le).trans (rounding n).1) (pow_pos (core_pos n) 4)
  unfold N at ht
  exact_mod_cast le_of_add_le_add_right ht

/-- The reciprocal length controls every finite-size consistency error
at fourth order in the critical scale. -/
theorem long_rate : Rate 4 (fun n => 1/N (long n)) := by
  have hh := width_pos
  refine ⟨1/(2*width)^2,by positivity,Eventually.of_forall fun n => ?_⟩
  rw [abs_of_pos (one_div_pos.mpr (size_pos _)),one_div ((2*width)^2),inv_mul_eq_div,
    div_le_div_iff₀ (size_pos _) (by positivity),one_mul,mul_comm (core n^4)]
  exact (rounding n).1

/-- Absolute control of the squared radius. -/
theorem ratio_square_rate : Rate 4 (fun n => spanRatio n^2-(2*width)^2) := by
  refine ⟨2,zero_lt_two,Eventually.of_forall fun n => ?_⟩
  change |spanRatio n^2-(2*width)^2| ≤ _
  rw [ratio_sq,abs_of_nonneg (sub_nonneg.mpr (rounding n).1)]
  linarith only [(rounding n).2]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
