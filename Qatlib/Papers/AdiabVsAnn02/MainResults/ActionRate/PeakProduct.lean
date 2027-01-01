/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Optimal exponential transfer between arbitrary peaks before the terminal limit
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

variable {θ φ ε : ℝ}

/-- For two moving local peaks every intervening edge has enough amplitude
to incur at most one instanton action. This includes a coalescing pair of peaks. -/
theorem peak_product (hw : Wells q t θ φ) (hq : 3 ≤ q) (hU : (U : Filter ℕ) ≤ atTop)
    (hs : Tendsto S U (𝓝 s)) (ht : s ∈ Set.Ico (0:ℝ) 1)
    (hm : ∀ᶠ n in U, Mode q n (S n) (X n))
    (hi : ∀ᶠ n in U, Peak n (X n) (I n)) (hj : ∀ᶠ n in U, Peak n (X n) (J n))
    (hij : ∀ᶠ n in U, I n ≤ J n) (hε : 0 < ε) :
    ∀ᶠ n in U, ∀ k, I n ≤ k → k < J n →
      X n (I n)*X n (J n) ≤ exp (n*(instantonAction q t θ φ+ε))*(X n k*X n (k+1)) := by
  obtain ⟨a,ha,ha'⟩ := site_limit hU (hi.mono fun _ h => h.1)
  obtain ⟨b,hb,hb'⟩ := site_limit hU (hj.mono fun _ h => h.1)
  have hu := peak_limit hU hs hm hi ha'
  have hv := peak_limit hU hs hm hj hb'
  have hi' := internal ht hu
  have hj' := internal ht hv
  have he := primitive_bound hw hq ⟨ht.1,ht.2.le⟩ hu hv (limit_order ha' hb' hij)
  let δ := ε/2
  have hd : 0 < δ := half_pos hε
  have ha₀ := shape_limit q δ ht.2 hi' ha'
  have hb₀ := shape_limit q δ ht.2 hj' hb'
  have hr : shape q s δ b-shape q s δ a < instantonAction q t θ φ+ε := by
    unfold shape
    linarith only [he,mul_le_mul_of_nonneg_left hb.2 hd.le,mul_nonneg hd.le ha.1,
      show δ < ε from half_lt_self hε]
  have hc := absorb hU (hb₀.sub ha₀) hr ((1-exp (-δ))^2)⁻¹ 0
  have hp : 0 < (1-exp (-δ))^2 :=
    pow_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))) _
  have hh := lower_tests hU hs ht.2 hm ha' hb' hi'.1 hj'.2 hd
  filter_upwards [hm,interior_left hi'.1 ha',interior_right hU hj'.2 hb',hh,hc]
    with n h hl hr' h₁ h₂
  intro k hk hk'
  have he' := h.amplification ht.2 hl hr' hk hk' hd h₁
  rw [pow_zero,mul_one,inv_mul_le_iff₀ hp] at h₂
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc _ (exp _)]
  exact he'.trans (mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (h.pos (by omega : k ≤ n)).le (h.pos (by omega : k+1 ≤ n)).le))

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
