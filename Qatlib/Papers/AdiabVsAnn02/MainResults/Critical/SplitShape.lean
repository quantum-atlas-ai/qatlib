/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Selected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The normalized double well in the transition window
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- Distance between the ordered physical minimizing positions. -/
def separation (X₀ Y₀ : ℕ → ℝ) (n : ℕ) := home (Y₀ n)-home (X₀ n)

/-- Relative signed displacement from the second minimum, measured in
units of the regularized separation. -/
def offset (F A : ℕ → ℝ) (I : ℕ → ℕ) (n : ℕ) :=
  coord (unitScale F) A I n*aspect F n-proportion F n

/-- Physical meaning of the relative displacement. -/
theorem offset_eq (X₀ Y₀ : ℕ → ℝ) (I : ℕ → ℕ) (n : ℕ) :
    offset (separation X₀ Y₀) (origin X₀) I n =
      (pos n (I n)-origin Y₀ n)/unitScale (separation X₀ Y₀) n := by
  let F := separation X₀ Y₀
  have hd : 0 < unitScale F n := (core_pos n).trans_le (le_max_left _ _)
  change scaled n (unitScale F n) (origin X₀ n) (pos n (I n))*relative n (unitScale F n)-
    F n/unitScale F n = _
  rw [displacement hd,← sub_div]
  simp only [F,separation,origin]
  congr 1
  ring

private theorem algebra (n : ℕ) (hd : 0 < d) (a b c : ℝ) :
    N n*(a*b^2*c^2)/d = (a*(c/d)^2/5)*(b/width n d)^2 := by
  have hw := width_pos n hd
  field_simp
  linarith only [congrArg (fun v => a*b^2*c^2*v) (width_identity n hd)]

/-- Exact scaled split energy as a squared displacement times a squared
relative offset, with a signed linear correction. -/
theorem split_shape (h : Twin (S n) (X₀ n) (Y₀ n)) (hi : I n ≤ n) :
    potential S (unitScale (separation X₀ Y₀)) (origin X₀) I n =
      (doubleScale (S n) (X₀ n) (Y₀ n) (pos n (I n))*
        offset (separation X₀ Y₀) (origin X₀) I n^2/5)*
        coord (unitScale (separation X₀ Y₀)) (origin X₀) I n^2+
      (slope (S n) (origin X₀ n) (pos n (I n))*aspect (separation X₀ Y₀) n)*
        coord (unitScale (separation X₀ Y₀)) (origin X₀) I n := by
  have hd : 0 < unitScale (separation X₀ Y₀) n := (core_pos n).trans_le (le_max_left _ _)
  rw [potential,scaled_energy n hd,origin,h.difference (Set.Ioo_subset_Icc_self (pos_range hi)),
    algebra n hd,offset_eq]
  simp only [coord,scaled,origin,aspect,unitScale]
  ring

/-- Regularity of the energy scale and of the normalized separation. -/
theorem split_bounds (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n))
    (hU : (U : Filter ℕ) ≤ atTop) :
    Scale U (unitScale (separation X₀ Y₀)) ∧ Limited U (proportion (separation X₀ Y₀)) := by
  have hb : ∀ᶠ n in U, separation X₀ Y₀ n ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [h] with n hn
    exact ⟨sub_nonneg.mpr (home_mono hn.pos.le hn.order),
      (sub_le_self _ (home_open hn.pos).1.le).trans (home_open (hn.pos.trans_le hn.order)).2.le⟩
  exact ⟨level_scale hU ⟨1,hb.mono fun _ e => (abs_of_nonneg e.1).trans_le e.2⟩,
    proportion_bound (hb.mono fun _ e => e.1)⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
