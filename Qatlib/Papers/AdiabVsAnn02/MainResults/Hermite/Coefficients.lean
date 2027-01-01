/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Limits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local uniform convergence of auxiliary spin coefficients
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite

open Real

open Critical BushGap Finset Filter Oscillator
open scoped Topology

variable {n i j k l m p : ℕ} {s a b h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g c : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ} {D : Grid}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- Coefficient in front of a squared difference divided by spacing squared. -/
def intensity (n i : ℕ) := 2*kineticRate*(Coherent.edge n i/N n)

/-- Exact physical normalization of the auxiliary kinetic term. -/
theorem intensity_eq (hs : 0 < σ) (n i : ℕ) :
    intensity n i/spacing n σ^2 = slope σ*Coherent.edge n i := by
  have hh := size_pos n
  rw [intensity,spacing,div_pow,radius_sq,slope]
  field_simp

/-- Kinetic coefficients cannot be negative, including at the endpoints. -/
theorem intensity_nonneg (n i : ℕ) : 0 ≤ intensity n i :=
  mul_nonneg (mul_nonneg zero_le_two kinetic_pos.le) (div_nonneg (sqrt_nonneg _) (size_pos _).le)

/-- The stiffness is globally at most its limiting value. -/
theorem intensity_upper (hi : i < n) : intensity n i ≤ kineticRate := by
  have ht : Coherent.edge n i/N n ≤ 1/2 :=
    (div_le_iff₀ (size_pos _)).mpr (by unfold N;linarith only [StrongField.edge_half hi])
  rw [intensity]
  linarith only [mul_le_mul_of_nonneg_left ht kinetic_pos.le]

/-- At bounded sites the stiffness approaches the constant kinetic coefficient. -/
theorem stiffness (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ)
    (hx : Tendsto (fun n => location n σ (I n)) U (𝓝 x)) :
    Tendsto (fun n => intensity n (I n)) U (𝓝 kineticRate) := by
  have hv := (central hU hs hx).sub (((core_zero hU).pow 3).div_const 2)
  rw [zero_pow (by decide),zero_div,sub_zero] at hv
  have hh := (span_cont hv).const_mul (2*kineticRate)
  have he : span (1/2) = 1/2 := by
    apply (sq_eq_sq₀ (show 0 ≤ span (1/2) from sqrt_nonneg _) (by norm_num)).mp
    rw [span_sq ⟨by norm_num,by norm_num⟩]
    norm_num
  rw [he,show 2*kineticRate*(1/2) = kineticRate by ring] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  have ht := tension_span n (I n) 0
  rw [tension,drive] at ht
  change 2*kineticRate*span (pos n (I n)-core n^3/2) = intensity n (I n)
  rw [intensity]
  linarith only [congrArg (kineticRate * ·) ht]

/-- The diagonal remainder vanishes at every convergent finite site. -/
theorem error_zero (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ)
    (hi : ∀ᶠ n in U, I n ≤ n)
    (hx : Tendsto (fun n => location n σ (I n)) U (𝓝 x)) :
    Tendsto (fun n => error n (I n)) U (𝓝 0) := by
  have hh := (((nodes hs hx).pow 4).div_const 2).add
    ((tendsto_const_nhds (x := (2:ℝ))).div ((span_cont (central hU hs hx)).pow 3)
      (pow_pos (span_pos ⟨by norm_num,by norm_num⟩) 3).ne')
  have ht := (eventually_ge_atTop 1).filter_mono hU
  apply squeeze_zero' _ _ (hh.div_atTop (size_top hU))
  · exact (ht.and hi).mono fun _ h => error_nonneg h.1 h.2
  filter_upwards [ht,hi] with n hn hj
  exact (le_div_iff₀ (size_pos _)).mpr (error_bound hn hj)

/-- The target potential is the limit of the actual finite spin potential. -/
theorem field_limit (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ)
    (hi : ∀ᶠ n in U, I n ≤ n) (hx : Tendsto (fun n => location n σ (I n)) U (𝓝 x)) (a : ℝ) :
    Tendsto (fun n => field n σ a (I n)) U (𝓝 (quartic a x)) := by
  have hc : Continuous (quartic a) := by unfold quartic;fun_prop
  have hu := ((hc.tendsto x).comp hx).add ((error_zero hU hs hi hx).const_mul (slope σ))
  simpa only [mul_zero,add_zero] using! hu

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
