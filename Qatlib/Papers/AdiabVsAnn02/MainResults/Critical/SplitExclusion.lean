/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.OtherWell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite lift excludes the second critical-scale location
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

/-- If a low layer approached the second well in the relative coordinate,
the finite shift alone would cost three halves of the path coefficient. -/
theorem other_shift (g : Setup U S X) (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n))
    (hs : Tendsto S U (𝓝 s)) (ht : s < 1)
    (he : Tendsto (offset (separation X₀ Y₀) (origin X₀) I) U (𝓝 0))
    (hr : Tendsto (aspect (separation X₀ Y₀)) U (𝓝 0)) :
    Tendsto (fun n => (shift (S n) (pos n (I n))-shift (S n) (origin X₀ n))/
      unitScale (separation X₀ Y₀) n) U (𝓝 (3*s/2)) := by
  let D := unitScale (separation X₀ Y₀)
  have hh : Tendsto (fun n => (pos n (I n)-origin Y₀ n)/D n) U (𝓝 0) :=
    he.congr' (Eventually.of_forall fun n => offset_eq X₀ Y₀ I n)
  have hp := g.shift_zero hs ht hh
  have hv := hp.add ((hs.const_mul 3).div_const 2)
  rw [zero_add] at hv
  apply hv.congr'
  filter_upwards [h,aspect_zero hr] with n hn hd
  have hy : (shift (S n) (origin Y₀ n)-shift (S n) (origin X₀ n))/D n = 3*S n/2 := by
    rw [origin,origin,hn.lift,mul_div_assoc]
    change 3*S n/2*proportion (separation X₀ Y₀) n = _
    rw [hd,mul_one]
  rw [← hy,← add_div,sub_add_sub_cancel]

/-- The small-separation upper bound rules out the second-well alternative
also for wells merging at the critical parameter. -/
theorem Low.exclude_close (hi : Low U S X I) (g : Setup U S X)
    (h : ∀ᶠ n in U, Twin (S n) (X₀ n) (Y₀ n)) (hv : Twin s x y)
    (hs : Tendsto S U (𝓝 s)) (hx : Tendsto X₀ U (𝓝 x)) (hy : Tendsto Y₀ U (𝓝 y))
    (he : Tendsto (offset (separation X₀ Y₀) (origin X₀) I) U (𝓝 0))
    (hr : Tendsto (aspect (separation X₀ Y₀)) U (𝓝 0))
    (hd : home y-home x ≤ 1/8) : False := by
  have ht := other_shift g h hs hv.stop he hr
  have hu := split_strict g h hv hs hx hy hr hd
  have hk := (split_bounds h g.large).1
  have hf := (tendsto_const_nhds (x := 7*s/5)).add (hk.error hs hv.stop)
  have ha := hi.estimate hk (origin X₀)
  suffices 3*s/2 ≤ 7*s/5+0 by linarith only [this,hv.time_lower]
  apply le_of_tendsto_of_tendsto ht hf
  filter_upwards [hi,h,hu,ha,hk.positive] with n hl hn hx' h₁ hp
  apply le_trans _ (h₁.trans (add_le_add hx'.le le_rfl))
  rw [potential]
  apply div_le_div_of_nonneg_right _ hp.le
  have hv' := hn.minima.1.trans_le (hn.lower (Set.Ioo_subset_Icc_self (pos_range hl.1)))
  unfold expanded origin
  linarith only [mul_le_mul_of_nonneg_left hv' (size_pos n).le]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
