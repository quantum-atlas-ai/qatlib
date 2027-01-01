/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Core
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Defect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponential decay beside a median of the forbidden-region action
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

variable {r c : ℝ}

/-- Round a fixed weight down to the lattice at size n. -/
def grid (u : ℝ) (n : ℕ) := ⌊u*n⌋₊

/-- The rounded layer tends to the prescribed limiting fraction. -/
theorem grid_limit (hl : l ≤ atTop) (hu : 0 ≤ u) :
    Tendsto (fun n => position n (grid u n)) l (𝓝 u) :=
  ((tendsto_nat_floor_mul_div_atTop hu).comp tendsto_natCast_atTop_atTop).mono_left hl

/-- At every site approaching the center of an admissible core, the amplitude
has the prescribed exponential upper bound, in the normalized eigenvector. -/
theorem core_decay (hw : Wells q s θ φ) (hU : (U : Filter ℕ) ≤ atTop)
    (hs : Tendsto S U (𝓝 s)) (hm : ∀ᶠ n in U, Mode q n (S n) (X n))
    (hd : Core q s θ φ r a c b δ)
    (hk : Tendsto (fun n => position n (P n)) U (𝓝 c)) :
    ∀ᶠ n in U, X n (P n) ≤ 2*exp (-(n*r)) := by
  obtain ⟨ha,hc,hc',hb,hδ,hmin,hl,hr⟩ := hd
  have h₁ := (locations hw).1.1.trans ha
  have h₂ := hb.trans (locations hw).2.1.2
  have ha' := grid_limit hU h₁.le
  have hb' := grid_limit hU ((h₁.trans hc).trans hc').le
  have ht := upper_tests hU hs hw.1.2 hm ha' hb' h₁ h₂ hδ hmin
  have hu := shape_limit q (-δ) hw.1.2 ⟨h₁,(hc.trans hc').trans h₂⟩ ha'
  have hv := shape_limit q (-δ) hw.1.2 ⟨(h₁.trans hc).trans hc',h₂⟩ hb'
  have hw' := shape_limit q (-δ) hw.1.2 ⟨h₁.trans hc,hc'.trans h₂⟩ hk
  filter_upwards [hm,ht,interior_right hU h₂ hb',order_limit ha' hk hc,order_limit hk hb' hc',
    (hw'.sub hu).eventually (lt_mem_nhds hl),(hv.sub hw').eventually (lt_mem_nhds hr)]
    with n h ht' hn hi hj he he'
  have hg := h.upper hn.le (fun m h₃ h₄ => ht' m ⟨h₃.le,h₄.le⟩) hi.le hj.le
  apply hg.trans
  rw [two_mul]
  unfold profile
  exact add_le_add
    (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg n)]))
    (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left he'.le (Nat.cast_nonneg n)]))

/-- Both endpoints of a single physical edge have the same decay bound. -/
theorem core_edge (hw : Wells q s θ φ) (hU : (U : Filter ℕ) ≤ atTop)
    (hs : Tendsto S U (𝓝 s)) (hm : ∀ᶠ n in U, Mode q n (S n) (X n))
    (hd : Core q s θ φ r a c b δ) :
    ∀ᶠ n in U, X n (grid c n) ≤ 2*exp (-(n*r)) ∧ X n (grid c n+1) ≤ 2*exp (-(n*r)) := by
  have hh := grid_limit hU (((locations hw).1.1.trans hd.1).trans hd.2.1).le
  exact (core_decay hw hU hs hm hd hh).and (core_decay hw hU hs hm hd (right_limit hU hh))

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
