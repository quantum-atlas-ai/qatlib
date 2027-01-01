/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CoolingGrid
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A discrete maximum across the band

The leading cost profile controls only separated values. We select
the maximum of the actual finite cost between two lattice points,
so oscillations in the remainder do not affect the argument.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier

open Filter Real Set
open scoped Topology Classical
variable {H : ℕ → ℕ → ℝ} {g : ℝ → ℝ} {m r : ℝ} {n : ℕ}

/-- Success is a visit to any globally minimizing bit string. -/
def Optimal (F : ℕ → ℝ) (z : Bits n) : Prop :=
  ∀ y : Bits n, F (hammingWeight z) ≤ F (hammingWeight y)

/-- Every valid layer can be compared with an optimal bit string. -/
theorem optimal_le {F : ℕ → ℝ} {z : Bits n} (hz : Optimal F z) {w : ℕ} (hw : w ≤ n) :
    F (hammingWeight z) ≤ F w := by
  by_contra h
  have hu (y : Bits n) : mark w y = 0 := by
    have hh : hammingWeight y ≠ w := fun e => h (e ▸ hz y)
    exact ite_eq_right hh
  have he : size n w = 0 := by simp [size,hu]
  exact (size_pos hw).ne' he

/-- The finite problem has a low comparison point to the left
and a band of lower energy to the right of its interior high point. -/
theorem lattice_margin (he : Expansion H r g) (hc : ContinuousOn g (Icc (0:ℝ) 1))
    (hl : LeftMinima g) (hg : HasDerivAt g m (1/2)) (hm : m < 0) :
    ∃ d ∈ Ioo (0:ℝ) (1/2), ∃ b ∈ Ioo d (1/2),
      ∀ᶠ n : ℕ in atTop,
        (∀ z : Bits n, Optimal (H n) z → hammingWeight z < grid d n) ∧
        ∀ w ≤ n, (w:ℝ)/n ∈ Icc b (1/2) → H n w < H n (grid d n) := by
  obtain ⟨a,ha,d,hd,b,hb,ε,hε,hmin,hmax⟩ := profile_margin hc hl hg hm
  have hd' : d ∈ Icc (0:ℝ) 1 := ⟨hd.1.le,by linarith [hd.2]⟩
  have h₁ := (grid_energy he ha (hc a ha)).eventually
    (gt_mem_nhds (show g a < g a+ε by linarith))
  have h₂ := (grid_energy he hd' (hc d hd')).eventually
    (lt_mem_nhds (show g d-ε < g d by linarith))
  refine ⟨d,hd,b,hb,?_⟩
  filter_upwards [eventually_ge_atTop 1,h₁,h₂,he.uniform hε] with n hn hu hv hw
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr := rpow_pos_of_pos hp r
  change normalized H r n (grid a n) < g a+ε at hu
  change g d-ε < normalized H r n (grid d n) at hv
  constructor
  · intro z hz
    by_contra! h
    have h₃ : (hammingWeight z:ℝ)/n ∈ Icc d 1 := by
      exact ⟨(grid_lower d hn).trans (div_le_div_of_nonneg_right (by exact_mod_cast h) hp.le),
        (div_le_one hp).mpr (by exact_mod_cast weight_le z)⟩
    have ht : normalized H r n (hammingWeight z) ≤ normalized H r n (grid a n) :=
      div_le_div_of_nonneg_right (optimal_le hz (grid_le ha.2 n)) hr.le
    linarith only [ht,hε,hu,hmin _ h₃,(abs_lt.mp (hw _ (weight_le z))).1]
  · intro w h₃ h₄
    have ht : normalized H r n w < normalized H r n (grid d n) := by
      linarith only [hv,hε,hmax _ h₄,(abs_lt.mp (hw _ h₃)).2]
    exact (div_lt_div_iff_of_pos_right hr).mp ht

private theorem choose_peak {F : ℕ → ℝ} {b δ : ℝ} {u v : ℕ} (hn : 0 < n)
    (hδ : 0 < δ) (hu : u ≤ v) (hv : v ≤ n)
    (hvl : b+δ ≤ (v:ℝ)/n) (hvr : (v:ℝ)/n ≤ 1/2-δ)
    (hm : ∀ w ≤ n, (w:ℝ)/n ∈ Icc b (1/2) → F w < F u) :
    ∃ k, u ≤ k ∧ Top F k v ∧ Band n k v δ := by
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (Finset.Icc u v) F
    ⟨u,Finset.mem_Icc.mpr ⟨le_rfl,hu⟩⟩
  obtain ⟨hu',hv'⟩ := Finset.mem_Icc.mp hk
  have hp : 0 < (n:ℝ) := by positivity
  have hx : (k:ℝ)/n < b := by
    by_contra! h
    have ht : (k:ℝ)/n ≤ (v:ℝ)/n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hv') hp.le
    exact (hm k (hv'.trans hv) ⟨h,by linarith⟩).not_ge
      (hmax u (Finset.mem_Icc.mpr ⟨le_rfl,hu⟩))
  refine ⟨k,hu',⟨hv',fun w hw hw' => hmax w (Finset.mem_Icc.mpr ⟨hu'.trans hw,hw'⟩)⟩,
    hδ,hv',hv,(div_le_iff₀ hp).mp hvr,?_⟩
  linarith only [(div_lt_iff₀ hp).mp hx,(le_div_iff₀ hp).mp hvl]

/-- The assumptions on the profile and its expansion supply a
macroscopic finite band. Every true minimizer is below its top. -/
theorem exists_band (he : Expansion H r g) (hc : ContinuousOn g (Icc (0:ℝ) 1))
    (hl : LeftMinima g) (hg : HasDerivAt g m (1/2)) (hm : m < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∃ k v, Top (H n) k v ∧ Band n k v δ ∧
      ∀ z : Bits n, Optimal (H n) z → hammingWeight z ≤ k := by
  obtain ⟨d,hd,b,hb,h⟩ := lattice_margin he hc hl hg hm
  let δ := (1/2-b)/4
  let c := b+2*δ
  have hδ : 0 < δ := by unfold δ; linarith [hb.2]
  have hdc : d ≤ c := by unfold c; linarith [hb.1]
  have hcl : b+δ < c := by unfold c; linarith
  have hcr : c < 1/2-δ := by unfold c δ; linarith [hb.2]
  have hv := grid_limit (hd.1.le.trans hdc)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop 1,h,hv.eventually (lt_mem_nhds hcl),
    hv.eventually (gt_mem_nhds hcr)] with n hn hx h₁ h₂
  have hl' : grid d n ≤ grid c n := Nat.ceil_mono
    (mul_le_mul_of_nonneg_right hdc (Nat.cast_nonneg n))
  have hr := grid_le (show c ≤ 1 by linarith) n
  obtain ⟨k,hk,ht,hb'⟩ := choose_peak hn hδ hl' hr (le_of_lt h₁) (le_of_lt h₂) hx.2
  exact ⟨k,grid c n,ht,hb',fun z hz => (hx.1 z hz).le.trans hk⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Annealing.Barrier
