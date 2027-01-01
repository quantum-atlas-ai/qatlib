/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Joining the two ranges of the adiabatic path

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


/-- The crossover location is allowed to depend on the actual degree of the minimum. -/
theorem combine (N D d s g : ℝ) (hn : 2 ≤ N) (hD : 1 ≤ D) (hd : 0 < d)
    (he : s < 1 → (1-s)/(N-1)^2 ≤ g) (hl : s*d-(1-s)*D ≤ g) :
    d/(2*(d+D)*(N-1)^2) ≤ g := by
  have hN : 1 ≤ (N-1)^2 := by nlinarith
  have hM : 1 ≤ (d+D)*(N-1)^2 := one_le_mul_of_one_le_of_one_le (by linarith) hN
  by_cases ha : d/(2*(d+D)) ≤ 1-s
  · have hs : s < 1 := sub_pos.mp (lt_of_lt_of_le (by positivity) ha)
    rw [div_mul_eq_div_div]
    exact le_trans (div_le_div_of_nonneg_right ha (sq_nonneg _)) (he hs)
  have hu : (1-s)*(2*(d+D)) < d := (lt_div_iff₀ (by positivity)).mp (lt_of_not_ge ha)
  refine le_trans (b := d/2) ?_ (by nlinarith)
  exact div_le_div_of_nonneg_left hd.le (by norm_num) (by nlinarith)

variable [Nontrivial V]

/-- The bound holds at every point of the closed path. Only the open right end
uses a positive single-peaked ground state. -/
theorem all_times (hc : G.Connected) (hd : 0 < d) (hx : AtLeast W x d)
    (hp : ∀ r ∈ Ico (0:ℝ) 1, PeakedAt G W r) (hs : s ∈ Icc (0:ℝ) 1) :
    d/(2*(d+G.degree x)*((Fintype.card V:ℝ)-1)^2) ≤ pathGap G W s := by
  have hn : (2:ℝ) ≤ Fintype.card V := by
    have h : 2 ≤ Fintype.card V := Fintype.one_lt_card
    exact_mod_cast h
  have hD : (1:ℝ) ≤ G.degree x := by
    have h : 1 ≤ G.degree x := hc.preconnected.degree_pos_of_nontrivial x
    exact_mod_cast h
  exact combine _ _ _ _ _ hn hD hd (fun h => early_bound h (hp s ⟨hs.1,h⟩))
    (late_bound G hs hx)

/-- Pointwise realization of the right-hand window in (78). -/
theorem equation_78 (hc : G.Connected) (hx : AtLeast W x 1)
    (hs : s ∈ Icc (1-1/(8*(G.maxDegree:ℝ))) 1) : 7/16 ≤ pathGap G W s := by
  have hd := degree_one hc
  have hd' : 0 < (8:ℝ)*G.maxDegree := by linarith
  have hm : 1-s ≤ 1/(8*(G.maxDegree:ℝ)) := by linarith [hs.1]
  have hu := (le_div_iff₀ hd').mp hm
  have ht := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hs.2)
  have h : s ∈ Icc (0:ℝ) 1 := ⟨by linarith,hs.2⟩
  have hg : (G.degree x:ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree x
  linarith [late_bound (d := 1) (x := x) (W := W) G h hx,mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr h.2),
    mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr h.2)]

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
