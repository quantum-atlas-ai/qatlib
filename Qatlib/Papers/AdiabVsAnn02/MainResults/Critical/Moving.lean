/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Diagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The moving rows that require control in a large-size limit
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

/-- A varying physical state along a free ultrafilter of sizes, outside every
fixed terminal window. -/
structure Setup (U : Ultrafilter ℕ) (S : ℕ → ℝ) (X : ℕ → Shape) : Prop where
  /-- The system size diverges. -/
  large : (U : Filter ℕ) ≤ atTop
  /-- Positive normalized physical ground states. -/
  modes : ∀ᶠ n in U, Band n (S n) (X n)
  /-- The total transverse coefficient diverges. -/
  field : Tendsto (fun n => N n*(1-S n)) U atTop

/-- A sequence of low-potential layers, allowing just the proven uniform error. -/
def Low (U : Ultrafilter ℕ) (S : ℕ → ℝ) (X : ℕ → Shape) (I : ℕ → ℕ) :=
  ∀ᶠ n in U, I n ≤ n ∧ expanded n (S n) (pos n (I n)) ≤ energy n (S n) (X n)+uniformError n (S n)

/-- A varying intermediate row between two low layers at diverging separation. -/
structure Interval (U : Ultrafilter ℕ) (S : ℕ → ℝ) (X : ℕ → Shape)
    (I J P : ℕ → ℕ) : Prop where
  /-- Underlying large-size regime. -/
  setup : Setup U S X
  /-- Low layer on the left. -/
  left : Low U S X I
  /-- Low layer on the right. -/
  right : Low U S X J
  /-- Strictly intermediate row. -/
  inside : ∀ᶠ n in U, I n < P n ∧ P n < J n
  /-- The two layers are separated by an unbounded number of steps. -/
  length : Tendsto (fun n => (J n:ℝ)-I n) U atTop

/-- Quantified target for one moving intermediate row. The bound may
initially depend on every moving choice and on the ultrafilter. -/
def BoundedRow (U : Ultrafilter ℕ) (S : ℕ → ℝ) (X : ℕ → Shape)
    (I J P : ℕ → ℕ) (C : ℕ → Fin 2) :=
  ∃ M : ℝ, ∀ᶠ n in U, Controlled n (S n) (X n) (C n) (P n) ((J n:ℝ)-I n) M

/-- Parameters along every such path are eventually physical. -/
theorem Setup.times (g : Setup U S X) : ∀ᶠ n in U, S n ∈ Set.Ico (0:ℝ) 1 :=
  g.modes.mono fun _ h => h.path.time

/-- Actual local peaks are low layers. -/
theorem Setup.low (g : Setup U S X)
    (h : ∀ᶠ n in U, Peak n (S n) (X n) (C n) (I n)) : Low U S X I := by
  filter_upwards [g.modes,h] with n hn hh
  exact ⟨hh.1,by linarith only [hn.peak hh,site_lower hn.path.size hh.1 hn.path.time (C n)]⟩

/-- All intermediate indices are physical. -/
theorem Interval.valid (g : Interval U S X I J P) : ∀ᶠ n in U, P n ≤ n := by
  filter_upwards [g.inside,g.right] with n hh hj
  exact hh.2.le.trans hj.1

/-- A larger comparison constant also bounds the row. -/
theorem controlled_mono {X : Shape} {c : Fin 2} (h : Controlled n s X c i d a)
    (hab : a ≤ b) : Controlled n s X c i d b := by
  have he := mul_le_mul_of_nonneg_right hab h.1.le
  exact ⟨h.1,h.2.1.trans he,h.2.2.trans he⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
