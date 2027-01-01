/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform row caps on both moving trial supports
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- Any threshold tending to infinity covers the two localized windows
eventually. This also treats sites approaching a zero endpoint of a trial. -/
theorem Basin.trial_cap (h : Basin U S D A X s a) (hf : Tendsto F U atTop) :
    ∀ᶠ n in U, ∀ j, j = Critical.center n (A n) ∨ j = Critical.center n (A n)+2*radius n (D n) →
      ∀ c i, i ∈ Set.Ioo (j-radius n (D n)) (j+radius n (D n)) →
      RowCap n j (S n) (energy n (S n) (X n)) (D n) (F n) c i := by
  apply ActionRate.all_choices
  intro J
  apply Ultrafilter.eventually_imp.mpr
  intro hj
  apply ActionRate.all_choices
  intro C
  apply ActionRate.all_choices
  intro I
  apply Ultrafilter.eventually_imp.mpr
  intro hi
  have hw := windows_fit h.scale h.center h.interior
  have hv : ∀ᶠ n in U, I n ≤ n := by
    filter_upwards [hw,hj,hi] with n hh ht ⟨_,he⟩
    obtain ⟨_,hr⟩ := hh
    omega
  have hz : Limited U (coord D A I) := by
    apply window_near h.scale h.center h.interior
    filter_upwards [hj,hi] with n ht ⟨hl,hr⟩
    constructor <;> omega
  have hu : ∀ᶠ n in U, rel (J n) (radius n (D n)) (I n) ∈ Set.Icc (-1:ℝ) 1 := by
    filter_upwards [hw,hj,hi,h.scale.radius_pos] with n ⟨hh,_⟩ ht he hp
    exact Set.Ioo_subset_Icc_self (rel_range hp (by omega) he)
  obtain ⟨u,_,hu'⟩ := compact_limit hu
  obtain ⟨v,hv'⟩ := (h.excess hv hz C).limit
  have hp := h.scale.kinetic_limit h.setup hv h.time (h.scale.position h.center hz)
    h.interior hu' C
  obtain ⟨r,hr⟩ := threshold (mul_pos (sub_pos.mpr h.before) (span_pos h.interior)) u v
  have hh := ((hv'.mul (bump_limit hu')).add hp).eventually_lt ((bump_limit hu').const_mul r) hr
  filter_upwards [hh,hf.eventually (eventually_ge_atTop r)] with n hn he
  exact hn.le.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))

/-- The true ordered gap is bounded above by twice the row allowance. -/
theorem Basin.gap_upper (h : Basin U S D A X s a) (hf : Tendsto F U atTop) :
    ∀ᶠ n in U, bushGapAt n (S n) ≤ 2*F n*D n := by
  filter_upwards [h.setup.modes,h.scale.positive,h.scale.radius_pos,
    windows_fit h.scale h.center h.interior,h.trial_cap hf] with n hn hd hp ⟨hl,hr⟩ hw
  exact gap_from_windows (k := Critical.center n (A n)+2*radius n (D n)) hn hd hp hl (by omega) (by omega) hw

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
