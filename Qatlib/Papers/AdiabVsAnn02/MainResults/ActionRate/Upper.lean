/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.UpperEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Matching upper rate from actual finite balancing parameters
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

/-- Every finite balancing pair satisfying the two large-peak conditions
eventually supplies the desired exponential upper bound. -/
theorem upper_pair (hw : Wells q t θ φ) (hq : 3 ≤ q) (hU : (U : Filter ℕ) ≤ atTop)
    (hp : ∀ᶠ n in U, Pair q n (S n) (X n) (I n) (J n))
    (hr : 0 < r) (hr' : r < instantonAction q t θ φ/2) :
    ∀ᶠ n : ℕ in U, symGapAt q n (S n) ≤ 128*(n:ℝ)^5*exp (n*(-2*r)) := by
  obtain ⟨ht,hi,hj⟩ := pair_limit hw hq hU hp
  obtain ⟨a,c,b,δ,hd⟩ := core_exists hw hr hr'
  have hm := hp.mono fun _ h => h.1
  have hl := hd.1.trans hd.2.1
  have hv := hd.2.2.1.trans hd.2.2.2.1
  have hh := grid_limit hU (((locations hw).1.1.trans hl).le)
  filter_upwards [hp,core_edge hw hU ht hm hd,order_limit hi hh hl,order_limit hh hj hv]
    with n h he ha hb
  exact h.1.upper_estimate ha.le hb h.2.2.1.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2 he.1 he.2

/-- Every one of the finite path gaps is an upper bound on its minimum. -/
theorem minimum_le (q n : ℕ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    symGap q n ≤ symGapAt q n s :=
  csInf_le (isCompact_Icc.image_of_continuousOn (symmetric_continuous q n).continuousOn).bddBelow
    ⟨s,hs,rfl⟩

/-- For every fixed rate strictly below the instanton action, the unscaled
minimum gap eventually decays at least that quickly. -/
theorem upper_gap (hw : Wells q t θ φ) (hq : 3 ≤ q) (hε : ε < instantonAction q t θ φ) :
    ∀ᶠ n : ℕ in atTop, symGap q n ≤ exp (-(n*ε)) := by
  have hh : max 0 (ε/2) < instantonAction q t θ φ/2 :=
    max_lt (half_pos hw.action_pos) (by linarith only [hε])
  obtain ⟨r,hr,hr'⟩ := exists_between hh
  have h₁ := (le_max_left _ _).trans_lt hr
  have h₂ : -2*r < -ε := by linarith only [(le_max_right _ _).trans_lt hr]
  apply all_limits
  intro U hU
  obtain ⟨S,hs⟩ := ActionRate.select ((pair_exists hq).filter_mono hU)
  obtain ⟨X,hx⟩ := ActionRate.select hs
  obtain ⟨I,hi⟩ := ActionRate.select hx
  obtain ⟨J,hp⟩ := ActionRate.select hi
  have he := upper_pair hw hq hU hp h₁ hr'
  filter_upwards [hp,he,absorb hU tendsto_const_nhds h₂ 128 5] with n h hg hb
  rw [← mul_neg]
  exact (minimum_le q n ⟨h.1.time.1,h.1.time.2.le⟩).trans (hg.trans hb)

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
