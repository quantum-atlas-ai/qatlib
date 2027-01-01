/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Prior

@[expose] public section

/-!
# Independent trials with adjustable success mass
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Draw

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small vacant support support_card count_support)

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] {z : X} {p : Fin k → Fin r × X}

/-- The acceptance coin and all fixed-size proposal registers. -/
abbrev Trial (X : Type) (r h : ℕ) := Bool × Sample X r h

/-- A Bernoulli weight, with the true outcome denoting a live proposal. -/
def coin (p : ℝ) (b : Bool) := if b then p else 1-p

/-- Total prior weight of the bounded count. -/
def total (h : ℕ) (F : ℕ → ℝ) := ∑ k : Fin (h+1), F k

/-- An admissible proposal has a normalized count, a legal coin
probability, and nonnegative count weights. -/
def Budget (h : ℕ) (F : ℕ → ℝ) (N : ℝ) :=
  (∀ k, 0 ≤ F k) ∧ 0 < total h F ∧ total h F ≤ 4*N

variable {F : ℕ → ℝ} {N : ℝ}

theorem Budget.positive (hb : Budget h F N) : 0 < N := by
  linarith only [hb.2.1,hb.2.2]

theorem Budget.coin (hb : Budget h F N) : total h F / (4*N) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg hb.2.1.le (mul_nonneg (by norm_num) hb.positive.le),
    (div_le_one (mul_pos (by norm_num) hb.positive)).mpr hb.2.2⟩

theorem Budget.normalized (hb : Budget h F N) :
    (∑ k : Fin (h+1), F k / total h F) = 1 := by
  rw [←Finset.sum_div]
  exact div_self hb.2.1.ne'

/-- Joint proposal law before the reversible success test. -/
def trial (v : Fin r × X → ℝ) (F : ℕ → ℝ) (N : ℝ) (s : Trial X r h) :=
  coin (total h F / (4*N)) s.1 * base v (fun k => F k / total h F) s.2

omit [DecidableEq X] in
theorem Budget.live (hb : Budget h F N) (v : Fin r × X → ℝ) (s : Sample X r h) :
    4 * trial v F N (true,s) = base v (fun k => F k / N) s := by
  simp only [trial,Draw.coin,ite_true,base]
  field_simp [hb.positive.ne',hb.2.1.ne']

open scoped Classical

/-- Reject any failed coin or invalid active prefix. -/
def pass (z : X) (s : Trial X r h) := s.1 = true ∧ keep z s.2

end Qatlib.Papers.LindbladSim16.MainResults.Draw
