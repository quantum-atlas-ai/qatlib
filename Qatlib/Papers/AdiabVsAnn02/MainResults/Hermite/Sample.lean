/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite.Subdivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One direction of the comparison with the auxiliary spin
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

/-- The stiffness across the whole sampled grid differs from the target
at most by an arbitrarily small relative error. -/
theorem sampled_kinetic (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ) (he : 0 < ε) (D : Grid) :
    ∀ᶠ n in U, ∀ l p, Placement D σ n l p → ∀ f, Dirichlet D.last f →
      kinetic n σ (sample D.last l p f) ≤
        p*((1+ε)*(kineticRate/D.step^2*jumps D.last f)) := by
  let K := (1+ε)*(kineticRate/D.step^2)
  have hD := D.positive
  have ht := kinetic_pos
  have hK : 0 ≤ K := by unfold K;positivity
  have hh := spacing_zero hU σ
  have hu := (((hh.const_sub D.step).pow 2).const_mul K)
  rw [sub_zero,show K*D.step^2 = (1+ε)*kineticRate by unfold K;field_simp] at hu
  have hl : kineticRate < (1+ε)*kineticRate := by linarith only [mul_pos he ht]
  filter_upwards [hh.eventually (gt_mem_nhds hD),hu.eventually (lt_mem_nhds hl)]
    with n hd hr l p d f hf
  have hp : 0 < (p:ℝ) := by exact_mod_cast d.count
  have hb : D.step-spacing n σ ≤ p*spacing n σ := by linarith only [d.width.2]
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hd.le) hb 2) hK
  rw [mul_pow] at hv
  have ht' : kineticRate/spacing n σ^2 ≤ K*(p:ℝ)^2 := by
    rw [div_le_iff₀ (sq_pos_of_pos (spacing_pos _ hs)),mul_assoc]
    exact hr.le.trans hv
  refine le_trans (b := K*(p:ℝ)^2*jumps n (sample D.last l p f)) ?_ ?_
  · rw [jumps,mul_sum]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← intensity_eq hs]
    exact (div_le_div_of_nonneg_right (intensity_upper (mem_range.mp hi))
      (sq_nonneg _)).trans ht'
  rw [hf.sample_jumps d.count d.valid]
  unfold K
  apply le_of_eq
  field_simp

/-- The physical potential has the same comparison, uniformly over all
nodal values, for each fixed coarse coverage. -/
theorem sampled_field (hU : (U : Filter ℕ) ≤ atTop) (hs : 0 < σ) (he : 0 < ε)
    (hc : D.Covers (time a) (shiftBy (time a)) c) :
    ∀ᶠ n in U, ∀ l p, Placement D σ n l p → ∀ f, Dirichlet D.last f →
      weighted n (shiftedField n σ a) (sample D.last l p f) ≤ p*((1+ε)*weighted D.last c f) := by
  have hu := spacing_zero hU σ
  have hv := hu.const_mul ((D.last:ℝ)+1)
  rw [mul_zero] at hv
  filter_upwards [uniform hU hs a D.radius he hv,hu.eventually (gt_mem_nhds zero_lt_one),
    (eventually_ge_atTop 1).filter_mono hU] with n hh ht hn l p d f hf
  have he' : (1+ε)*weighted D.last c f = weighted D.last (fun i => (1+ε)*c i) f := by
    simp only [weighted,mul_assoc,mul_sum]
  rw [he']
  apply hf.sample_weighted d.count d.valid
  intro i hi j hj
  obtain ⟨hm,hr,y,hy,hz,hw⟩ := d.sites hs ht.le hi hj
  have hq := (abs_le.mp ((hh _ hm hr).2 y hw)).2
  have h (k : ℕ) (hk : k ≤ D.last) (ha : |y-D.atIndex k| ≤ D.step) :
      shiftedField n σ a (l+(p*i+j)) ≤ (1+ε)*c k := by
    obtain ⟨hl,hv'⟩ := hc k hk
    linarith only [hq,hv' y ha,le_mul_of_one_le_right he.le hl]
  exact ⟨(by linarith only [shifted_ge hs hn hm a,sq_nonneg (location n σ (l+(p*i+j)))]),
    h i hi.le hy,h (i+1) hi hz⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Hermite
