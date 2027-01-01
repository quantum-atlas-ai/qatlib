/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeGain
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeNear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform inverse-square-root lower bound for Eq. (33)

The displacement of the mean gives a direct gain outside resonance.
In the complementary region the filled node and the binomial mass
give the required order uniformly. Continuity covers the last step.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Coherent Real Set Tunneling
variable {m : ℕ} {d s : ℝ}

/-- The minimum of the actual spike gap for an explicit field. -/
def minimumGap (n : ℕ) (d : ℝ) := sInf (spikeFieldGap n d '' Icc (0:ℝ) 1)

private theorem saving (hm : 0 < m) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    let x := 4*(m:ℝ)*p-m
    x^2+2*m ≤ 384*√(m:ℝ)*(x^2+(m:ℝ)*mass (4*m) p m/16) := by
  intro x
  have hx : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hy : 1 ≤ √(m:ℝ) := by
    simpa using sqrt_le_sqrt hx
  have hz := mul_le_mul_of_nonneg_right hy (sq_nonneg x)
  rcases le_total (x^2) ((m:ℝ)/2) with h|h
  · have hu := mul_le_mul_of_nonneg_left (near_mass hm hp h) (Nat.cast_nonneg (α := ℝ) m)
    linarith only [hu,h,hx,mul_nonneg (sqrt_nonneg (m:ℝ)) (sq_nonneg x)]
  · have hu := mass_pos hp (show m ≤ 4*m by omega)
    have hh : 0 ≤ √(m:ℝ)*m*mass (4*m) p m := by positivity
    linarith only [hh,h,hz,sq_nonneg x]

/-- Uniform scale comparison for an arbitrary positive driving field. -/
theorem scale_lower (hs : s ∈ Icc (0:ℝ) 1) :
    min 1 d ≤ 2*scale d s := by
  have ha : (1-s)*d ≤ scale d s :=
    le_of_sq_le_sq (by rw [scale_sq]; linarith [sq_nonneg s]) (by unfold scale; positivity)
  have hb : s ≤ scale d s :=
    le_of_sq_le_sq (by rw [scale_sq]; linarith [sq_nonneg ((1-s)*d)]) (by unfold scale; positivity)
  linarith only [ha,hb,mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) d) hs.1,
    mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) d) (sub_nonneg.mpr hs.2)]

/-- Before the final endpoint the gap has the lower bound in units
of the local one-spin energy. -/
theorem scaled_lower (hm : 0 < m) (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1) :
    scale d s ≤ 384*√(m:ℝ)*spikeFieldGap (4*m) d s := by
  let p := bias d s
  let x := 4*(m:ℝ)*p-m
  have hn : 0 < (m:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ (show 0 < x^2+2*m by positivity)
  have h₁ := mul_le_mul_of_nonneg_left (saving hm (interior hd hs)) (scale_pos hd hs).le
  have h₂ := mul_le_mul_of_nonneg_left (gain hm hd hs)
    (show 0 ≤ 384*√(m:ℝ) by positivity)
  unfold x p
  linarith only [h₁,h₂]

/-- The actual ordered gap on the full closed path is bounded
below by an inverse square root for all positive multiples of four. -/
theorem gap_lower (hm : 0 < m) (hd : 0 < d) (hs : s ∈ Icc (0:ℝ) 1) :
    min 1 d/(384*√((4*m:ℕ):ℝ)) ≤ spikeFieldGap (4*m) d s := by
  have h : Ico (0:ℝ) 1 ⊆
      {t | min 1 d/(384*√((4*m:ℕ):ℝ)) ≤ spikeFieldGap (4*m) d t} := by
    intro t ht
    change min 1 d/(384*√((4*m:ℕ):ℝ)) ≤ _
    rw [div_le_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat,
      sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ)=2 by
        rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]]
    linarith only [scale_lower (d := d) (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1,ht.2.le⟩),
      scaled_lower hm hd ht]
  have hh := closure_minimal h (isClosed_le continuous_const (spike_continuous (4*m) d))
  rw [closure_Ico zero_ne_one] at hh
  exact hh hs

/-- The finite lower estimate holds at the attained minimum. -/
theorem minimum_lower (hm : 0 < m) (hd : 0 < d) :
    min 1 d/(384*√((4*m:ℕ):ℝ)) ≤ minimumGap (4*m) d := by
  obtain ⟨_,hs,he⟩ := spike_attains (4*m) d
  exact (gap_lower hm hd hs).trans_eq he

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
