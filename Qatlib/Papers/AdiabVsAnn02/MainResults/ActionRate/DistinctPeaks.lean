/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.TwoPeaks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A cut requiring exponential transfer must separate different limiting weights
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
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}

variable {r : ℝ}

/-- A pair of peaks converging to the same interior location cannot
sustain an exponentially large obstruction. -/
theorem no_collapse (hU : (U : Filter ℕ) ≤ atTop) (hr : 0 < r)
    (hs : Tendsto S U (𝓝 s)) (hs' : s < 1)
    (hp : ∀ᶠ n in U, Bottleneck q n (S n) (X n) (I n) (J n) (P n) (exp (n*r)))
    (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hi : Tendsto (fun n => position n (I n)) U (𝓝 a))
    (hj : Tendsto (fun n => position n (J n)) U (𝓝 a)) : False := by
  have hm := hp.mono fun _ h => h.1
  obtain ⟨c,hc,hf⟩ := field_limit hs hs' hm
  have he := lower_tests hU hs hs' hm hi hj ha.1 ha.2 zero_lt_one
  have h₁ := shape_limit q 1 hs' ha hi
  have h₂ := shape_limit q 1 hs' ha hj
  let d := (1-exp (-1))^2
  have hd : 0 < d := pow_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))) _
  have hz := h₂.sub h₁
  rw [sub_self] at hz
  have ht := absorb hU hz hr (d*c)⁻¹ 0
  obtain ⟨n,h,hI,hJ,ht',he',hf'⟩ := (hp.and ((interior_left ha.1 hi).and
    ((interior_right hU ha.2 hj).and (ht.and (he.and hf))))).exists
  obtain ⟨hh,hj',⟨hl,hv⟩,_,_,hx⟩ := h
  have hf₀ := hf' (P n) (hv.trans_le hj')
  rw [pow_zero,mul_one,inv_mul_le_iff₀ (mul_pos hd hc)] at ht'
  have hb := hh.amplification hs' hI hJ hl hv zero_lt_one he'
  have hy := (hh.pos (hl.trans (hv.trans_le hj').le)).le
  have hu := (hh.pos hj').le
  have hw := mul_le_of_le_one_right (mul_nonneg hy hu)
    ((mul_le_of_le_one_right hy (hh.unit hj')).trans (hh.unit (hl.trans (hv.trans_le hj').le)))
  rw [← sq] at hw
  have hg := mul_pos (hh.pos (hv.trans_le hj').le) (hh.pos (hv.trans_le hj'))
  have hi' := (mul_le_mul_of_nonneg_right ht' hg.le).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf₀ hd.le) (exp_pos _).le) hg.le)
  apply hx.not_ge
  apply hw.trans
  apply le_of_mul_le_mul_left _ hd
  refine hb.trans (hi'.trans_eq ?_)
  unfold flux
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
