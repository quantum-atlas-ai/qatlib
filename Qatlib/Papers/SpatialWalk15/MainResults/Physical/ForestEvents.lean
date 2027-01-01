/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ForestLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Most roots have large tree neighborhoods and a spread of degrees

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory
open SimpleGraph hiding degree
open scoped Classical
namespace Forest
open Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k v w u z : V}
variable {G A : SimpleGraph V} {r n m R L : ℕ} {p : unitInterval}
variable {a b c d ε δ η σ : ℝ}
open Sparse (degree degree_pos small small_pos small_pow small_limit window)
open ProbabilityTheory
variable {P Q : ∀ m : ℕ, Sample m → Prop}


/-- The two-degree Fourier bound has ample room at these new orders. -/
theorem wave_test (hm : 4 ≤ m) :
    FrequencyTest (nodes m) m (prob m) (small m^7) := by
  have hp : 0 < m := by omega
  have hs := small_pos hp
  have hn : 4 ≤ nodes m := hm.trans (Nat.le_self_pow (by omega : 128*(m+1) ≠ 0) m)
  have hn' : (4:ℝ) ≤ nodes m := by exact_mod_cast hn
  refine ⟨hp,by positivity,?_,prob_half (by omega),?_⟩
  · rw [small_pow,← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact Sparse.power_mono hp (by decide)
  have he : (m:ℝ)^2/16 = (nodes m:ℝ)/2*((prob m:ℝ)*(small m^7)^2/8) := by
    have hv := nodes_pos hp
    rw [prob_eq hp,degree,small_pow]
    field_simp
    ring
  rw [he,Nat.cast_sub (by omega : 2 ≤ nodes m),Nat.cast_ofNat]
  have hd := (prob m).2.1
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- No interval of diameter m⁵ contains a positive fraction of all
vertex degrees. The interval may depend on the graph. -/
theorem degree_spread (ha : 0 < a) :
    Frequent (fun m G => Dispersed G a (window m)) := by
  have ht : Tendsto (fun m => (1/(nodes m:ℝ)+20/(m:ℝ))/a^2) atTop (𝓝 0) := by
    have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp nodes_limit
    simpa only [Function.comp_apply,zero_div,add_zero] using
      ((hu.const_div_atTop 1).add
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 20)).div_const (a^2)
  apply via_limit ht
  filter_upwards [eventually_ge_atTop 4] with m hm
  have hf : FrequencyTest (Fintype.card (Site m)) m (prob m) (small m^7) := by
    simpa only [Site,Fintype.card_fin] using wave_test hm
  have h₀ := nodes_pos (by omega : 0 < m)
  simpa only [Site,Fintype.card_fin] using hf.crowding
    (by simpa only [Site,Fintype.card_fin] using h₀) (Sparse.window_width hm) ha

/-- The product of the edge probability and the squared ball bound
is at most 1/m. -/
theorem exposure_cost (hm : 4 ≤ m) :
    (prob m:ℝ)*((1+2*degree m)^reach m)^2 ≤ small m := by
  have hp : 0 < m := by omega
  have hn := nodes_pos hp
  have hx : 4 ≤ (m:ℝ) := by exact_mod_cast hm
  have hu : 1+2*degree m ≤ (m:ℝ)^17 := by
    have hh : 1 ≤ (m:ℝ)^16 := one_le_pow₀ (by linarith)
    rw [degree,show 17 = 16+1 by decide,pow_succ _ 16]
    linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ (m:ℝ)^16 by positivity)]
  have hd := degree_pos hp
  rw [prob_eq hp,small,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  have hv := pow_le_pow_left₀ (pow_nonneg (by positivity) (reach m))
    (pow_le_pow_left₀ (by positivity) hu (reach m)) 2
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hd.le)
    (Nat.cast_nonneg m)).trans ?_
  rw [degree,← pow_mul,← pow_mul,← pow_add,← pow_succ,nodes_real]
  exact pow_le_pow_right₀ (by linarith) (by unfold reach; omega)

/-- At any fixed root the probability of an exposed chord subject to
the degree cap is at most 2/m. -/
theorem root_cost (hm : 4 ≤ m) (i : Site m) :
    chance (prob m) {G : Sample m | Capped G (2*degree m) ∧ chord G i (reach m)} ≤
      2*small m := by
  have hu := (chord_bound (prob m) i (reach m) (2*degree m)).trans (exposure_cost hm)
  have hl : 1/2 ≤ 1-(prob m:ℝ) := by linarith [prob_half (by omega : 2 ≤ m)]
  have hk := (mul_le_mul_of_nonneg_right hl
    (by exact measureReal_nonneg : 0 ≤ chance (prob m)
      {G : Sample m | Capped G (2*degree m) ∧ chord G i (reach m)})).trans hu
  linarith

/-- Impose the degree bound separately. Failures of the deletion
test then occur at a vanishing fraction of the roots. -/
theorem few_chords (ha : 0 < a) :
    Frequent (fun m G => tally (fun i => Capped G (2*degree m) ∧ chord G i (reach m)) <
      a*nodes m) := by
  have hu : Tendsto (fun m => (2*small m)/a) atTop (𝓝 0) := by
    simpa using (small_limit.const_mul 2).div_const a
  apply via_limit hu
  filter_upwards [eventually_ge_atTop 4] with m hm
  have hn : 0 < Fintype.card (Site m) := by
    simpa [Site] using nodes_pos (by omega : 0 < m)
  have he := few_exceptions hn ha
    (fun (G : Sample m) i => Capped G (2*degree m) ∧ chord G i (reach m)) (root_cost hm)
  simpa only [Site,Fintype.card_fin] using he

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
