/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform estimates on all intermediate rows of a comparison interval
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

/-- A nonnegative scalar majorizing both requirements on one interior row. -/
def score (n : ℕ) (s : ℝ) (X : Shape) (L : ℝ) (b : Fin 2) (k : ℕ) :=
  |(site n k s b-energy n s X)*L^2/leftHop n k s b|+
    |(leftHop n k s b-rightHop n k s b)*L/leftHop n k s b|

/-- A pointwise score bound on a positive link implies both dimensionless inequalities. -/
theorem controlled_score {X : Shape} (hh : score n s X L b₀ i ≤ M)
    (hx : 0 < leftHop n i s b₀) (hl : 0 ≤ L) : Controlled n s X b₀ i L M := by
  refine ⟨hx,(div_le_iff₀ hx).mp ?_,(div_le_iff₀ hx).mp ?_⟩
  · exact ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))).trans hh
  rw [abs_sub_comm]
  unfold score at hh
  rw [abs_div,abs_div,abs_mul (leftHop n i s b₀-rightHop n i s b₀),
    abs_of_pos hx,abs_of_nonneg hl] at hh
  exact (le_add_of_nonneg_left (div_nonneg (abs_nonneg _) hx.le)).trans hh

/-- Uniform bounds for a finite family follow by choosing the worst row
and admitting an arbitrary pair of moving branch and layer indices. -/
theorem all_scores (hij : ∀ᶠ n in U, I n ≤ J n)
    (hh : ∀ (K : ℕ → ℕ) (B : ℕ → Fin 2), (∀ᶠ n in U, K n ∈ Set.Icc (I n) (J n)) →
      (∀ᶠ n in U, 0 < leftHop n (K n) (S n) (B n)) ∧
      Limited U (fun n => score n (S n) (X n) ((J n:ℝ)-I n) (B n) (K n))) :
    ∃ M : ℝ, ∀ᶠ n in U, ∀ b k, I n < k → k < J n →
      Controlled n (S n) (X n) b k ((J n:ℝ)-I n) M := by
  have he := hij.mono fun n h =>
    maximize (score n (S n) (X n) ((J n:ℝ)-I n)) h
  obtain ⟨C,he⟩ := select he
  obtain ⟨K,he⟩ := select he
  obtain ⟨M,hM⟩ := (hh K C (he.mono fun _ e => e.1)).2
  refine ⟨M,?_⟩
  apply ActionRate.all_choices
  intro B
  apply ActionRate.all_choices
  intro P
  apply Ultrafilter.eventually_imp.mpr
  intro hl
  apply Ultrafilter.eventually_imp.mpr
  intro hr
  have hp := (hh P B ((hl.and hr).mono fun _ e => ⟨e.1.le,e.2.le⟩)).1
  filter_upwards [he,hM,hp,hl,hr] with n hn hv ht h₁ h₂
  have hs := (hn.2 (B n) (P n) ⟨h₁.le,h₂.le⟩).trans ((le_abs_self _).trans hv)
  exact controlled_score hs ht (sub_nonneg.mpr (by exact_mod_cast (h₁.trans h₂).le))

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
