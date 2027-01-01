/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Density
public import Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit.Warm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Choosing the cutoff in a nontracking run

The temperature dividing hot and cold proposals may depend on how close
the root probability bound must be to one half. Once that tolerance is
fixed, the cutoff is independent of n and of the entire proposal list.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit

open Annealing Annealing.Bush Finset
open scoped Classical
variable {n : ℕ}

/-- A tilt a and cutoff rate b chosen for band parameter s. -/
def Chosen (s : ℕ) (a b : ℝ) : Prop :=
  1 < a ∧ 0 < ratio s a ∧ ratio s a < b ∧ 63/64 < b ∧ b < 1

/-- Such parameters exist for arbitrarily narrow bands. -/
theorem choose (s : ℕ) : ∃ a b, Chosen s a b := by
  obtain ⟨a,ha,h₀,hr⟩ := exists_tilt s
  obtain ⟨b,hb,he⟩ := exists_between (max_lt hr (by norm_num : (63/64:ℝ) < 1))
  exact ⟨a,b,ha,h₀,(max_lt_iff.mp hb).1,(max_lt_iff.mp hb).2,he⟩

/-- Base of the cold activation bound on the central band. -/
def slow (b : ℝ) := 1+(b-1)/5

variable {s : ℕ} {a b : ℝ}

/-- The cutoff is strictly positive. -/
theorem Chosen.pos (h : Chosen s a b) : 0 < b := h.2.1.trans h.2.2.1

/-- High-rate steps are warmer than the earlier tracking threshold. -/
theorem Chosen.warm (h : Chosen s a b) : Real.exp (-1) ≤ b :=
  unit_rate.2.trans ((by norm_num : (1/2:ℝ) ≤ 63/64).trans h.2.2.2.1.le)

/-- The cutoff lies below the infinite-temperature value. -/
theorem Chosen.lt (h : Chosen s a b) : b < 1 := h.2.2.2.2

/-- Both tail factors remain strictly inside the unit interval. -/
theorem Chosen.decay (h : Chosen s a b) :
    ratio s a / b ∈ Set.Ioo (0:ℝ) 1 ∧ slow b ∈ Set.Ioo (0:ℝ) 1 := by
  refine ⟨⟨div_pos h.2.1 h.pos,(div_lt_one h.pos).mpr h.2.2.1⟩,?_⟩
  unfold slow
  constructor <;> linarith [h.pos,h.lt]

/-- The tail allowance is nonnegative. -/
theorem Chosen.loss_nonneg (h : Chosen s a b) (n : ℕ) : 0 ≤ loss s n a b :=
  mul_nonneg (inv_nonneg.mpr h.pos.le) (pow_nonneg h.decay.1.1.le _)

/-- Once the rate drops below b, entering via the root near half
weight has a uniformly exponentially small probability. -/
theorem Chosen.suppression (h : Chosen s a b) (hs : 1 ≤ s) (hn : (2*s+2)^2 ≤ n)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ b) : (x^block s n)^s ≤ slow b ^ n := by
  have hb : b ≤ slow b^5 := by
    have he := one_add_mul_le_pow (show -(2:ℝ) ≤ (b-1)/5 by linarith [h.pos]) 5
    norm_num at he
    unfold slow
    linarith
  rw [← pow_mul,mul_comm (block s n) s]
  refine (pow_le_pow_left₀ hx (hu.trans hb) _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_of_le_one h.decay.2.1.le h.decay.2.2.le (block_linear hs hn)

end Qatlib.Papers.AdiabVsAnn02.MainResults.FirstVisit
