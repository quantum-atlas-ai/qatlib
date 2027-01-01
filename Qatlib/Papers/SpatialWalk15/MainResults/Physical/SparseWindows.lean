/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SparseLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sparse degree windows and their exceptional mass

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Sparse

variable {m n k : ℕ} {a b c d t x ε : ℝ}

/-- Width in integer degrees, deliberately well above a constant and
below the standard deviation. -/
def window (m : ℕ) := (m:ℝ)^5

/-- Its corresponding energy scale. -/
theorem window_energy (m : ℕ) :
    window m / degree m^2 = small m^27 := by
  rw [window,degree,small_pow]
  by_cases h : m = 0
  · simp [h]
  field_simp

/-- The n−2 other neighbors provide enough decay even at the smallest
frequency in the kernel. -/
theorem frequencies (hm : 4 ≤ m) :
    FrequencyTest (order m) m (density m) (small m^7) := by
  have hp : 0 < m := by omega
  have ht : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hs := small_pos hp
  have hn : 4 ≤ order m := hm.trans (Nat.le_self_pow (by decide : 128 ≠ 0) m)
  have hn' : (4:ℝ) ≤ order m := by exact_mod_cast hn
  refine ⟨hp,by positivity,?_,?_,?_⟩
  · rw [small_pow,← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact power_mono hp (by decide)
  · rw [density_eq hp,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [power_mono hp (by decide : 1 ≤ 112)]
  have he : (m:ℝ)^2/16 = (order m:ℝ)/2*((density m:ℝ)*(small m^7)^2/8) := by
    rw [order_real,density_eq hp,small_pow]
    field_simp
    ring
  rw [he,Nat.cast_sub (by omega : 2 ≤ order m),Nat.cast_ofNat]
  have hd := (density m).2.1
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The harmonic sum is large on every degree difference inside the
window. -/
theorem window_width (hm : 4 ≤ m) : (m:ℝ)*small m^7*window m ≤ 1/2 := by
  have hp : 0 < m := by omega
  have ht : (4:ℝ) ≤ m := by exact_mod_cast hm
  rw [window,small_pow]
  field_simp
  linarith

/-- Two predetermined distinct vertices are outside one another's
degree window with high probability, uniformly over the pair. -/
theorem separated_pair (hm : 4 ≤ m) {i j : Site m} (he : i ≠ j) :
    chance (density m) {G : Sample m | |valence G i-valence G j| ≤ window m} ≤ 20/m := by
  have hf : FrequencyTest (Fintype.card (Site m)) m (density m) (small m^7) := by
    simpa only [Site,Fintype.card_fin] using frequencies hm
  exact hf.near he (window_width hm)

/-- Uniformly in the choice of the center, only a vanishing fraction
of degrees can occupy any window on the stated energy scale. -/
theorem dispersed (ha : 0 < a) :
    Likely (fun m G => Dispersed G a (window m)) := by
  have ht : Tendsto (fun m => (1/(order m:ℝ)+20/(m:ℝ))/a^2) atTop (𝓝 0) := by
    have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp order_limit
    simpa only [Function.comp_apply,zero_div,add_zero] using
      ((hu.const_div_atTop 1).add
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 20)).div_const (a^2)
  apply likely_of_bound ht
  filter_upwards [eventually_ge_atTop 4] with m hm
  have hf : FrequencyTest (Fintype.card (Site m)) m (density m) (small m^7) := by
    simpa only [Site,Fintype.card_fin] using frequencies hm
  have h₀ := order_pos (by omega : 0 < m)
  simpa only [Site,Fintype.card_fin] using hf.crowding
    (by simpa only [Site,Fintype.card_fin] using h₀) (window_width hm) ha

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
