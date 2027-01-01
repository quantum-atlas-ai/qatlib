/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Corridor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sharp comparison theorem with moving length and energy units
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
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X Y : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- A controlled doubled interval localizes the gap in the chosen units. -/
theorem Packet.corridor (e : Packet U S D X Y P I J C) (h : Corridor U S D G X I J a)
    (hl : Limited U (fun n => D n*length (P n) (J n)^2/G n)) :
    Sharp U S D := by
  have hi := e.data.mono fun _ v => v.right
  have he := (h.rows I C (beyond_start hi)).2.2
  have hh : ∀ (K : ℕ → ℕ) (B : ℕ → Fin 2),
      (∀ᶠ n in U, K n ∈ Set.Icc (I n) (Beyond I J n)) →
      (∀ᶠ n in U, 0 < leftHop n (K n) (S n) (B n)) ∧
      Limited U (fun n => score n (S n) (X n) ((Beyond I J n:ℝ)-I n) (B n) (K n)) := by
    intro K B hk
    obtain ⟨ha,hb,hc⟩ := h.rows K B hk
    exact row_score h.positive e.positive ha h.limit_pos hc hb h.square h.linear
  obtain ⟨r,hr,hx⟩ := compare_up_to_pin e.setup hi h.valid h.roots hh C
  exact e.kinetic he hr hx h.positive hl (half_pos h.limit_pos) (h.root e.setup hi) h.edges

/-- Bounded scaled positions control the branch-change factor on the physical root edge. -/
theorem root_loss (g : Setup U S X)
    (hi : Limited U (fun n => pos n (I n)/(1-S n))) :
    Limited U (fun n => rootLoss n (I n) (S n)) :=
  ((fixed U 4).add ((fixed U 4).mul hi)).add (limited ((fixed U 4).div_top g.field))

/-- Scaling the number of intervening layers gives the squared comparison
also on the interval doubled past the pin. -/
theorem Packet.square (e : Packet U S D X Y P I J C) (hg : ∀ᶠ n in U, 0 < G n)
    (hl : Limited U (fun n => D n*length (P n) (J n)^2/G n)) :
    Limited U (fun n => D n*((Beyond I J n:ℝ)-I n)^2/G n) := by
  apply ((fixed U 4).mul hl).le
  filter_upwards [e.data,hg,e.positive] with n hn ht hd
  have hh := doubled hn.left hn.right
  rw [abs_of_nonneg (by positivity : 0 ≤ D n*((Beyond I J n:ℝ)-I n)^2/G n),
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ht.le
  unfold Beyond
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.1 hh.2 2) hd.le]

/-- Index difference between a site in the extended interval and its first layer. -/
theorem Packet.step_distance (e : Packet U S D X Y P I J C)
    (hh : ∀ᶠ n in U, 0 < H n) (hl : Limited U (fun n => length (P n) (J n)/H n))
    (hk : ∀ᶠ n in U, K n ∈ Set.Icc (I n) (Beyond I J n)) :
    Limited U (fun n => ((K n:ℝ)-I n)/H n) := by
  apply ((fixed U 2).mul hl).le
  filter_upwards [e.data,hh,hk] with n hn ht hu
  have hi : (I n:ℝ) ≤ K n := by exact_mod_cast hu.1
  have hj : (K n:ℝ) ≤ Beyond I J n := by exact_mod_cast hu.2
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hi) ht.le),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ht.le
  exact (sub_le_sub hj le_rfl).trans (doubled hn.left hn.right).2

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
