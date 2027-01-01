/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.ChainSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform separation from the band for a mode large at the root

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
variable {S D : Finset V} {x y z₀ f g : V → ℝ} {q t B M K C L₀ : ℝ}
variable {E : ℝ}
variable {u₀ : ℕ → ℝ} {κ : ℝ}

/-- The radius times the branching tolerance tends to zero. -/
theorem scaled_width : Tendsto (fun m => widthAt m * m) atTop (𝓝 0) := by
  have ht : Tendsto (fun m => small m^5) atTop (𝓝 0) := by simpa using small_limit.pow 5
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [widthAt,pow_succ _ 5,mul_assoc,small,one_div,inv_mul_cancel₀ (by positivity),mul_one]

/-- The numerical budget required by the local geometry holds eventually. -/
theorem depth_budget : ∀ᶠ m in atTop, 6*widthAt m*reach m ≤ 1 := by
  have ht := (scaled_width.const_mul 12).add (width_limit.const_mul 18)
  filter_upwards [ht.eventually (gt_mem_nhds (show 12*0+18*0 < (1:ℝ) by norm_num))]
    with m hm
  simp only [reach,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith

/-- There is a fixed spectral margin for every positive minimum root
amplitude. Neither the potential nor the number of vertices is restricted. -/
theorem exclude_band (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ᶠ m in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {i : V}
        {B E K : ℝ} {x y : V → ℝ},
        Wave G i (reach m) B (widthAt m) E K x y → c ≤ x i → 2+κ < |E| := by
  obtain ⟨L,hL⟩ := exists_nat_gt (4/(c/2)^2)
  have hp : (0:ℝ) < L := lt_trans (by positivity) hL
  have hb := (div_lt_iff₀ (by positivity)).mp hL
  let δ := c/2/L
  have hd : 0 < δ := by unfold δ; positivity
  have hs : L*δ ≤ c/2 := le_of_eq (mul_div_cancel₀ _ hp.ne')
  let κ := min 1 (δ^2/8)
  have hu : κ ≤ 1 := min_le_left _ _
  have hk : 0 < κ := by unfold κ; positivity
  have hj : 4*κ < δ^2 := by
    linarith [show κ ≤ δ^2/8 from min_le_right _ _,sq_pos_of_pos hd]
  have hl := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 24).add
    (scaled_width.const_mul 64)
  refine ⟨κ,hk,hu,?_⟩
  filter_upwards [eventually_ge_atTop L,eventually_gt_atTop 0,
    hl.eventually (gt_mem_nhds (show 0+64*0 < δ^2-4*κ by linarith))] with m hm hm' ht
  intro V _ _ G i B E K x y h hx
  have hn : m ≤ reach m := by unfold reach; omega
  have hf : Chain (fun r => radial G i B r x) m (widthAt m) E := by
    refine ⟨?_,fun _ hr => h.bounded (hr.trans hn),fun _ hr => h.step_bound (hr.trans hn)⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono
      (Nat.succ_le_succ hn)) (fun _ _ _ => sq_nonneg _)).trans (h.geo.radial_total h.unit)
  exact hf.outside (tolerance_pos hm').le hm hd.le hc (by rwa [radial_start]) hs hb
    hk.le hu (by linarith)

end Forest

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
