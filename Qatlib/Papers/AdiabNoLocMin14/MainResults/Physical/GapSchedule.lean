/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.FullInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The uniform bound of (80) and its precise scope

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {W u v w f g ψ : V → ℝ} {a b c d E F s t : ℝ} {x y z : V}


variable [Nontrivial V]

/-- The first range in section six, with the printed constant from (79). -/
theorem equation_79 (hc : G.Connected)
    (hp : ∀ r ∈ Ico (0:ℝ) 1, PeakedAt G W r)
    (hs : s ∈ Icc (0:ℝ) (1-1/(8*(G.maxDegree:ℝ)))) :
    (1/(8*(G.maxDegree:ℝ)))/
      (2*(8*G.maxDegree*width W+G.maxDegree)*(Fintype.card V:ℝ)^2) ≤ pathGap G W s := by
  have hd := degree_one hc
  have hu : 0 < 1/(8*(G.maxDegree:ℝ)) := by positivity
  have ht : s < 1 := by linarith [hs.2]
  have hn : (1:ℝ) < Fintype.card V := by exact_mod_cast (Fintype.one_lt_card (α := V))
  have hb := mul_nonneg (show 0 ≤ 8*(G.maxDegree:ℝ) by positivity) (width_nonneg W)
  have hv := coarser hn hb hd
  refine le_trans ?_ (early_bound ht (hp s ⟨hs.1,ht⟩))
  rw [div_eq_mul_one_div (1/_),div_eq_mul_one_div (1-s)]
  exact mul_le_mul (by linarith [hs.2]) hv
    (div_nonneg zero_le_one (by have := width_nonneg W;positivity)) (by linarith)

/-- A concrete polynomial denominator in (80), uniform over the closed interval.
The proof works already for two vertices. -/
theorem equation_80 (hc : G.Connected) (hx : AtLeast W x 1)
    (hp : ∀ r ∈ Ico (0:ℝ) 1, PeakedAt G W r) (hs : s ∈ Icc (0:ℝ) 1) :
    1/(144*(G.maxDegree:ℝ)^2*width W*(Fintype.card V:ℝ)^2) ≤ pathGap G W s := by
  have hn : 1 < (Fintype.card V:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := V))
  have hd := degree_one hc
  have he : (G.degree x:ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree x
  have hb := lower_width hx
  have hm : 2*(1+(G.degree x:ℝ)) ≤ 144*(G.maxDegree:ℝ)^2*width W := by
    have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 144*(G.maxDegree:ℝ)^2)
    nlinarith
  refine le_trans ?_ (all_times hc zero_lt_one hx hp hs)
  apply one_div_le_one_div_of_le (mul_pos (by positivity) (pow_pos (by linarith) 2))
  exact mul_le_mul hm (by nlinarith) (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) (G.degree x)])

/-- The previous argument applies simultaneously along any schedule with values on the path. -/
theorem schedule_gap (hc : G.Connected) (hx : AtLeast W x 1)
    (hp : ∀ r ∈ Ico (0:ℝ) 1, PeakedAt G W r) (schedule : ℝ → ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, schedule t ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    1/(144*(G.maxDegree:ℝ)^2*width W*(Fintype.card V:ℝ)^2) ≤
      pathGap G W (schedule t) := equation_80 hc hx hp (h _ ht)

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
