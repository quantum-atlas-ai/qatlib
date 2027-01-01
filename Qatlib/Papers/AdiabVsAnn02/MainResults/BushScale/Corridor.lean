/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.KineticScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A sharp gap comparison on an extended interval of physical rows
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

/-- On branch one the transformed coefficient is the unmodified transverse link. -/
theorem raw_left (n i : ℕ) (s : ℝ) : leftHop n i s 1 = drive s*prevEdge n i := by
  simp [leftHop,tilt]

/-- Parameters on a segment extended past the pin, with common kinetic scale G. -/
structure Corridor (U : Ultrafilter ℕ) (S D G : ℕ → ℝ) (X : ℕ → Shape)
    (I J : ℕ → ℕ) (a : ℝ) : Prop where
  /-- The last layer is physical. -/
  valid : ∀ᶠ n in U, Beyond I J n ≤ n
  /-- Positive kinetic scale. -/
  positive : ∀ᶠ n in U, 0 < G n
  /-- Positive limiting left coupling. -/
  limit_pos : 0 < a
  /-- Endpoint root ratios remain bounded. -/
  roots : Limited U (fun n => rootLoss n (I n) (S n))
  /-- Squared length cost on the extended interval. -/
  square : Limited U (fun n => D n*((Beyond I J n:ℝ)-I n)^2/G n)
  /-- Linear length cost on the extended interval. -/
  linear : Limited U (fun n => ((Beyond I J n:ℝ)-I n)/G n)
  /-- Uniform kinetic limits, drift comparison and energy control. -/
  rows : ∀ (K : ℕ → ℕ) (B : ℕ → Fin 2), (∀ᶠ n in U, K n ∈ Set.Icc (I n) (Beyond I J n)) →
    Tendsto (fun n => leftHop n (K n) (S n) (B n)/G n) U (𝓝 a) ∧
    Limited U (fun n => leftHop n (K n) (S n) (B n)-rightHop n (K n) (S n) (B n)) ∧
    Limited U (fun n => (site n (K n) (S n) (B n)-energy n (S n) (X n))/D n)

/-- The left endpoint is part of every such interval. -/
theorem beyond_start (h : ∀ᶠ n in U, I n ≤ J n) :
    ∀ᶠ n in U, I n ∈ Set.Icc (I n) (Beyond I J n) :=
  h.mono fun _ e => ⟨le_rfl,e.trans (Nat.le_succ_of_le (Nat.le_add_right _ _))⟩

/-- A lower comparison for the root coefficient follows from the
branch-one left link and the original degree weights. -/
theorem Corridor.root (h : Corridor U S D G X I J a)
    (g : Setup U S X) (hi : ∀ᶠ n in U, I n ≤ J n) :
    ∀ᶠ n in U, a/2*G n ≤ rootHop n (S n) := by
  have he := (h.rows I (fun _ => 1) (beyond_start hi)).1
  filter_upwards [he.eventually (lt_mem_nhds (half_lt_self h.limit_pos)),h.positive,g.modes,
    h.valid,beyond_start hi] with n hn hg hv ht hh
  have hk := (lt_div_iff₀ hg).mp hn
  rw [raw_left] at hk
  have hu := Critical.link_sum hv.path.size (hh.2.trans ht)
  have hl : prevEdge n (I n) ≤ N n :=
    (le_add_of_nonneg_right (show 0 ≤ edge n (I n) from sqrt_nonneg _)).trans hu
  exact hk.le.trans (mul_le_mul_of_nonneg_left hl (half_pos (sub_pos.mpr hv.path.time.2)).le)

/-- The same lower comparison on every ordinary link up to the pin. -/
theorem Corridor.edges (h : Corridor U S D G X I J a) :
    ∀ᶠ n in U, ∀ k, I n ≤ k → k < J n → a/2*G n ≤ drive (S n)*edge n k := by
  apply ActionRate.all_choices
  intro K
  apply Ultrafilter.eventually_imp.mpr
  intro hl
  apply Ultrafilter.eventually_imp.mpr
  intro hr
  have hk : ∀ᶠ n in U, K n+1 ∈ Set.Icc (I n) (Beyond I J n) := by
    filter_upwards [hl,hr] with n h₁ h₂
    unfold Beyond beyond
    exact ⟨by omega,by omega⟩
  have he := (h.rows (fun n => K n+1) (fun _ => 1) hk).1
  filter_upwards [he.eventually (lt_mem_nhds (half_lt_self h.limit_pos)),h.positive] with n hn hg
  have hv := (lt_div_iff₀ hg).mp hn
  rw [raw_left,prev_next] at hv
  exact hv.le

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
