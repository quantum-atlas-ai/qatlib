/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A single low row witnesses the mass forced by a pinned state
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
variable {X Y : Shape} {x y₀ : Site n → ℝ}

/-- At the chosen threshold, negative contributions outside the low set may be dropped. -/
theorem total_le (n : ℕ) (s r : ℝ) (Y : Shape) :
    ∑ z, gain n s r Y z ≤ ∑ z ∈ lowSet n s r, gain n s r Y z := by
  rw [lowSet,sum_filter]
  apply sum_le_sum
  intro z _
  split
  · exact le_rfl
  rename_i h
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h)) (sq_nonneg _)

/-- A comparison vector at the last low layer, together with a low row
where its weighted contribution is maximal. -/
structure Witness (n : ℕ) (s δ : ℝ) (X Y : Shape) (p i j : ℕ) (c : Fin 2) : Prop where
  /-- Pinned comparison vector. -/
  pin : Pin n s X Y j
  /-- Left endpoint below threshold. -/
  first : Near n s (energy n s X+δ) p
  /-- Right endpoint below threshold. -/
  last : Near n s (energy n s X+δ) j
  /-- The comparison row lies to the right of the first layer. -/
  left : p ≤ i
  /-- The comparison row is no later than the pin. -/
  right : i ≤ j
  /-- Low energy at the chosen branch. -/
  low : site n i s c ≤ energy n s X+δ
  /-- The gain from this one row controls the total normalized deficit. -/
  bound : δ-2*bushGapAt n s ≤
    2*length p j*((energy n s X+δ-site n i s c)*Y c i^2)

/-- Construct the comparison from any positive physical ground mode.
The choice of the pin is independent of the maximizing row. -/
theorem witness (h : Band n s X) (hd : 0 ≤ δ) :
    ∃ Y p i j c, Witness n s δ X Y p i j c := by
  have he := low_nonempty h (le_add_of_nonneg_right hd)
  obtain ⟨p,j,hp,hj,_,hr,hc⟩ := low_length he
  obtain ⟨Y,hy⟩ := choose_pin h hj.1
  let r := energy n s X+δ
  obtain ⟨z,hz,ht⟩ := exists_max_image _ (gain n s r Y) he
  have hh : site n z.2 s z.1 ≤ r := (mem_filter.mp hz).2
  have hv : 0 ≤ gain n s r Y z := mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg _)
  refine ⟨Y,p,z.2,j,z.1,hy,hp,hj,(hr z hz).1,(hr z hz).2,hh,?_⟩
  apply (hy.total δ).trans
  apply (total_le n s r Y).trans
  apply (sum_le_sum (g := fun _ => gain n s r Y z) ht).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc hv

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
