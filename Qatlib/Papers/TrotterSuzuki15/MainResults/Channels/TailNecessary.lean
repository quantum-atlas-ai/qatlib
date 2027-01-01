/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.IntegerPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Necessity of the precision exponent for arbitrary signed products
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}
open SourceTermCount

/-- Precision threshold excluding the empty list, independent
of both the proposed circuit and its free phase. -/
def fine := min 1 (tailConstant / 2)

/-- The high-accuracy regime contains a positive interval. -/
theorem fine_pos : 0 < fine := lt_min zero_lt_one (half_pos tail_positive)

/-- Any successful legal word in this regime has at least one pulse. -/
theorem nonempty (he : 0 < ε) (hu : ε ≤ fine) (xs : List (Gate Space))
    (hw : ∀ G ∈ xs, Legal G) {c : ℂ} (hc : ‖c‖ = 1)
    (hx : ‖residual xs c‖ ≤ ε) : 1 ≤ xs.length := by
  by_contra! h
  have hl : xs.length = 0 := by omega
  have ht := (lower_tail (m := 1) (by decide) xs hw hc (by rw [hl]; norm_num)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  rw [Nat.cast_one,one_pow,div_one] at ht
  have h₁ := hu.trans (min_le_left _ _)
  have h₂ := hu.trans (min_le_right _ _)
  nlinarith [tail_positive]

/-- Constant for the universal lower count in eleventh-power form. -/
def lowerCoefficient := tailConstant^4/128^11

/-- This lower constant is strictly positive. -/
theorem lowerCoefficient_pos : 0 < lowerCoefficient := by
  have := tail_positive
  unfold lowerCoefficient
  positivity

/-- Every legal word with the requested precision obeys the
same count exponent, allowing arbitrary signed times, ordering
and a free output phase. -/
theorem necessary_bound (he : 0 < ε) (hu : ε ≤ fine) (xs : List (Gate Space))
    (hw : ∀ G ∈ xs, Legal G) {c : ℂ} (hc : ‖c‖ = 1)
    (hx : ‖residual xs c‖ ≤ ε) :
    lowerCoefficient ≤ (xs.length:ℝ)^11 * ε^8 := by
  have hl : (1:ℝ) ≤ xs.length := by exact_mod_cast nonempty he hu xs hw hc hx
  have H : 1 ≤ 8*(xs.length:ℝ) := by linarith
  let m := nextInteger 4 (8*xs.length) (by decide)
  obtain ⟨hm,h₁,h₂⟩ := chosen_bound (by decide : 0 < 4) H
  have hu' : (xs.length:ℝ) < (m:ℝ)^4/8 := by
    change 8*(xs.length:ℝ) < (m:ℝ)^4 at h₁
    linarith
  have hh := (lower_tail hm xs hw hc hu').trans (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have h₃ : tailConstant ≤ ε^2*(m:ℝ)^11 := (div_le_iff₀ (by positivity)).mp hh
  rw [lowerCoefficient,div_le_iff₀ (by norm_num)]
  calc
    _ ≤ (ε^2*(m:ℝ)^11)^4 := pow_le_pow_left₀ tail_positive.le h₃ _
    _ = ε^8*((m:ℝ)^4)^11 := by ring
    _ ≤ ε^8*((2:ℝ)^4*(8*xs.length))^11 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)
    _ = _ := by ring

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
