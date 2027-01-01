/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Alignment
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The fine physical potential is bounded by each fixed scalar trial
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- Positive lower normalization of the physical diagonal in the critical window. -/
theorem Window.positive (w : Window U S α β) :
    ∀ᶠ n in U, ∀ i, i ≤ n → 1 ≤ weight n (S n) β i :=
  w.coercive.mono fun _ h i hi => (le_add_of_nonneg_left (sq_nonneg _)).trans (h i hi)

/-- Comparison of an individual sampled weight with both endpoint envelopes. -/
theorem Window.nodal (w : Window U S α β) (hc : D.Covers α β c) (he : 0 < ε) :
    ∀ᶠ n in U, ∀ l p, Fit D n l p → ∀ i, i < D.last → ∀ j, j < p →
      0 ≤ weight n (S n) β (l+(p*i+j)) ∧
      weight n (S n) β (l+(p*i+j)) ≤ (1+ε)*c i ∧
      weight n (S n) β (l+(p*i+j)) ≤ (1+ε)*c (i+1) := by
  filter_upwards [w.positive,w.local_estimate (R := D.radius) he (w.rounding D)]
    with n hp hv l p d i hi j hj
  obtain ⟨y,hy,hz,ht⟩ := d.near hi hj
  obtain ⟨hm,hn⟩ := d.interior hi hj
  have hu := (abs_le.mp ((hv _ hn (d.bounded (Nat.le_add_right _ _) hm.le)).2 y ht)).2
  have h (k : ℕ) (hk : k ≤ D.last) (ha : |y-D.atIndex k| ≤ D.step) :
      weight n (S n) β (l+(p*i+j)) ≤ (1+ε)*c k := by
    obtain ⟨hl,hh⟩ := hc k hk
    linarith only [hu,hh y ha,le_mul_of_one_le_right he.le hl]
  exact ⟨zero_le_one.trans (hp _ hn),h i hi.le hy,h (i+1) hi hz⟩

/-- The upper physical diagonal estimate is simultaneous for arbitrary
linear combinations because the comparison is pointwise. -/
theorem Window.sample_weight (w : Window U S α β) (hc : D.Covers α β c) (he : 0 < ε) :
    ∀ᶠ n in U, ∀ l p, Fit D n l p → ∀ f, Dirichlet D.last f →
      weighted n (weight n (S n) β) (sample D.last l p f) ≤
        p*((1+ε)*weighted D.last c f) := by
  filter_upwards [w.nodal hc he] with n hn l p d f hf
  have hh := hf.sample_weighted (c := fun i => (1+ε)*c i) d.count d.valid (hn l p d)
  have ht : weighted D.last (fun i => (1+ε)*c i) f = (1+ε)*weighted D.last c f := by
    simp only [weighted,mul_assoc,mul_sum]
  rw [ht] at hh
  exact hh

/-- The diagonal part alone bounds the true fine-grid mass. -/
theorem Window.mass_le (w : Window U S α β) :
    ∀ᶠ n in U, ∀ f, mass₁ n f ≤ weighted n (weight n (S n) β) f := by
  filter_upwards [w.positive] with n hn f
  exact sum_le_sum fun i hi => le_mul_of_one_le_left (sq_nonneg _)
    (hn i (Nat.le_of_lt_succ (mem_range.mp hi)))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
