/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushOutside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial weights on the complete auxiliary spin

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- Spatial coordinate on the longer spin, retaining its own indices. -/
def coord (n : ℕ) := site (long n)

/-- Uniform polynomial growth across all sites of the comparison problem. -/
def Growth (H : ℕ → ℕ → ℝ) :=
  ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ j, j ≤ long n →
    |H n j| ≤ C*weightAt (coord n j)^k

/-- Any bounded scalar family gives an admissible weight. -/
theorem Rate.grow (h : Rate 0 X) : Growth (fun n _ => X n) := by
  obtain ⟨C,hC,hc⟩ := h.bound
  exact ⟨0,C,hC,hc.mono fun _ hh _ _ => by rwa [pow_zero,mul_one]⟩

/-- Constants have polynomial growth of degree zero. -/
theorem constant_growth (a : ℝ) : Growth (fun _ _ => a) := (constant_rate a).grow

/-- Position itself is an admissible weight. -/
theorem coord_growth : Growth coord := by
  refine ⟨1,1,zero_lt_one,Eventually.of_forall fun _ _ _ => ?_⟩
  rw [one_mul,pow_one]
  exact le_add_of_nonneg_left zero_le_one

/-- Every larger degree is admissible in a given growth estimate. -/
theorem Growth.bound (h : Growth H) :
    ∃ k, ∀ l : ℕ, k ≤ l → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ i, i ≤ long n →
      |H n i| ≤ C*weightAt (coord n i)^l := by
  obtain ⟨k,C,hC,h⟩ := h
  refine ⟨k,fun l hl => ⟨C,hC,?_⟩⟩
  filter_upwards [h] with n hn i hi
  exact (hn i hi).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (weight_ge _) hl) hC.le)

/-- Sums of weights. -/
theorem Growth.add (h : Growth H) (g : Growth W) : Growth (fun n i => H n i+W n i) := by
  obtain ⟨k,hk⟩ := h.bound
  obtain ⟨l,hl⟩ := g.bound
  obtain ⟨C,hC,hc⟩ := hk (k+l) (by omega)
  obtain ⟨D,hD,hd⟩ := hl (k+l) (by omega)
  refine ⟨k+l,C+D,add_pos hC hD,?_⟩
  filter_upwards [hc,hd] with n hn hm i hi
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hn i hi) (hm i hi))

/-- Products of weights. -/
theorem Growth.mul (h : Growth H) (g : Growth W) : Growth (fun n i => H n i*W n i) := by
  obtain ⟨k,C,hC,h⟩ := h
  obtain ⟨l,D,hD,g⟩ := g
  refine ⟨k+l,C*D,mul_pos hC hD,?_⟩
  filter_upwards [h,g] with n hn hm i hi
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hn i hi) (hm i hi) (abs_nonneg _) ((abs_nonneg _).trans (hn i hi))

/-- Differences of weights. -/
theorem Growth.sub (h : Growth H) (g : Growth W) : Growth (fun n i => H n i-W n i) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add ((constant_growth (-1)).mul g)

/-- Any fixed power of an admissible weight is admissible. -/
theorem Growth.pow (h : Growth H) (k : ℕ) : Growth (fun n i => H n i^k) := by
  induction k with
  | zero => simpa using constant_growth 1
  | succ k ih => simpa only [pow_succ] using ih.mul h

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
