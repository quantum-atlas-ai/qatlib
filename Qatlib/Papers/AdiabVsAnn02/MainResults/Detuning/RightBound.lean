/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Outside
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.LeftBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform finite row separation on every trailing interval away from the left well
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

/-- For every right segment whose limiting left endpoint is strictly beyond
the first well, a single adjusted allocation works simultaneously for every
row, including the last. -/
theorem right_rows (hw : Wells 3 s θ φ) (hU : (U : Filter ℕ) ≤ atTop)
    (ha : weight θ < a) (ht : Tendsto (fun n => position n (P n)) U (𝓝 a)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in U, ∀ i, P n < i → i ≤ n →
      factor n*bottom 3 s-1/40/n < rowFloor n i s (weight φ) δ := by
  obtain ⟨δ,hδ,hd⟩ := positive_band hw
  refine ⟨δ,hδ,?_⟩
  apply all_choices
  intro I
  apply Ultrafilter.eventually_imp.mpr
  intro hi
  apply Ultrafilter.eventually_imp.mpr
  intro hi'
  obtain ⟨u,hu,hx⟩ := site_limit hU hi'
  rcases eq_or_ne u (weight φ) with he|he
  · subst u
    exact near_right hw hδ hU hx
  have hk := ha.trans_le (limit_order ht hx (hi.mono fun _ h => h.le))
  have hh := row_limit s δ (locations hw).2.1 hu.1 hU hi' hx
  have hv := away_right hw hδ hd ⟨hk,hu.2⟩ he
  have hl := ((factor_limit hU).mul_const (bottom 3 s)).sub (mesh hU (1/40))
  rw [one_mul,sub_zero] at hl
  exact hl.eventually_lt hh hv

/-- At fixed switch time every row on the selected trailing segment has a
uniform positive residual above the true ground energy after edge allocation. -/
theorem separation (hw : Wells 3 s θ φ) (hU : (U : Filter ℕ) ≤ atTop)
    (ha : weight θ < a) (ht : Tendsto (fun n => position n (P n)) U (𝓝 a)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in U, ∀ x, Mode 3 n s x → ∀ i, P n < i → i ≤ n →
      outgoing n i s (weight φ) δ+incoming n i s (weight φ) δ+1/200/n ≤ excess 3 n i s x := by
  obtain ⟨δ,hδ,hr⟩ := right_rows hw hU ha ht
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hr,(left_bound hw).filter_mono hU,(eventually_ge_atTop 1).filter_mono hU]
    with n he hl hn
  intro x h i hi hi'
  have hi₀ := he i hi hi'
  have hl₀ := hl x h
  rw [rowFloor] at hi₀
  rw [excess_eq 3 hn]
  simp only [div_eq_mul_inv] at hi₀ hl₀ ⊢
  linarith only [hi₀,hl₀]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
