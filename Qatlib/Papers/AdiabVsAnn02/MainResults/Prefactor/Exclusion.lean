/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# No flux obstruction can exceed the action by the chosen polynomial
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

variable {L d σ H : ℝ}

/-- A cut that violates the requested polynomial estimate already
violates the weaker exponential one. This permits the use of all
previously proved limit and localization results. -/
theorem weaken (h : Bottleneck q n s x i j k (charge n r H)) (hh : 1 ≤ H) :
    Bottleneck q n s x i j k (exp (n*r)) := by
  obtain ⟨hm,hj,ht,hi,hj',he⟩ := h
  refine ⟨hm,hj,ht,hi,hj',?_⟩
  have hg : 1 ≤ n := by have := hm.1; omega
  have hp := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hg)
  apply lt_of_le_of_lt _ he
  apply mul_le_mul_of_nonneg_right _ (hm.flux_pos (ht.2.trans_le hj)).le
  exact exp_le_exp.mpr (le_add_of_nonneg_right
    (mul_nonneg (show 0 ≤ 8*H+5 by linarith only [hh]) hp))

/-- A sequence converging to the first or last well eventually belongs
to the smaller interior band. -/
theorem internal_peaks (hc : Admissible a b c)
    (hi : Tendsto (fun n => position n (I n)) l (𝓝 a))
    (hj : Tendsto (fun n => position n (J n)) l (𝓝 b)) :
    ∀ᶠ n in l, position n (I n) ∈ band (2*c) ∧ position n (J n) ∈ band (2*c) := by
  have ha : a ∈ Set.Ioo (2*c) (1-2*c) := ⟨hc.2.1,hc.2.2.1.trans hc.2.2.2⟩
  have hb : b ∈ Set.Ioo (2*c) (1-2*c) := ⟨hc.2.1.trans hc.2.2.1,hc.2.2.2⟩
  filter_upwards [hi.eventually (isOpen_Ioo.mem_nhds ha),hj.eventually (isOpen_Ioo.mem_nhds hb)]
    with n h₁ h₂
  exact ⟨Set.Ioo_subset_Icc_self h₁,Set.Ioo_subset_Icc_self h₂⟩

/-- The exact action exponent plus a single fixed logarithmic loss
suffices to rule out all obstructions along any cofinal ultrafilter. -/
theorem no_obstruction (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hr : Regularity q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L)
    (hh : Suitable q t (weight θ) (weight φ) (margin (weight θ) (weight φ)) L H)
    (hU : (U : Filter ℕ) ≤ atTop)
    (hp : ∀ᶠ n in U, Bottleneck q n (S n) (X n) (I n) (J n) (P n)
      (charge n (instantonAction q t θ φ) H)) : False := by
  have he := hp.mono fun _ h => weaken h hh.1
  obtain ⟨ht,ha,hb⟩ := bottleneck_limit hw hq hU hw.action_pos he
  obtain ⟨_,hi,hj⟩ := two_peaks hU hw.action_pos ht hw.1.2.le he
  have hF := obstruction_frame hw hq hU hw.action_pos he
  have hI := internal_peaks (admissible hw) ha hb
  obtain ⟨ε,hε,hk⟩ := field_limit ht hw.1.2 (he.mono fun _ h => h.1)
  have hn := (mesh hU 1).eventually (gt_mem_nhds (lt_min hε (margin_bounds hw).1))
  have hl := log_absorb (2*areaConstant q t (weight θ) (weight φ) L)
  have hx : ∀ᶠ _n : ℕ in U, False := by
    filter_upwards [hp,hi,hj,hF,hI,hk,hn,hl.filter_mono hU,
      (scale_eventually hh.1).filter_mono hU] with n h hi' hj' hf hs hd hh' hl' he'
    have hv := h.2.2.1.2.trans_le h.2.1
    have h₁ := le_of_lt (lt_of_lt_of_le hh' (min_le_left _ _))
    have h₂ := le_of_lt (lt_of_lt_of_le hh' (min_le_right _ _))
    exact h.2.2.2.2.2.not_ge (hf.charge hw hr hh he' h₂ hl' hi' hj' hs.1 hs.2 h.2.2.1.1
      h.2.2.1.2 (h₁.trans (hd _ hv)))
  exact hx.exists.elim fun _ h => h

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
