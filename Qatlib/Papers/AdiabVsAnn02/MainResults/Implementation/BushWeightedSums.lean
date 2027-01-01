/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Summation of polynomially weighted remainder estimates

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

/-- A polynomially growing integrand, with a size-dependent prefactor,
sums to an error of the same order against a moment-controlled array. -/
theorem Moments.integrate (h : Moments L₁ U V)
    (hh : ∀ᶠ n in atTop, ∀ i, i < L₁ n →
      |W n i| ≤ C*core n^p*weightAt (U n i)^k*V n i) (hc : 0 < C) :
    Rate p (fun n => ∑ i ∈ range (L₁ n), W n i) := by
  obtain ⟨D,hD,hd⟩ := h.bound k
  refine ⟨C*D,mul_pos hc hD,?_⟩
  filter_upwards [hh,hd] with n hn hm
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (mul_pos hc (pow_pos (core_pos n) p)).le)
  rw [mul_sum]
  exact sum_le_sum fun i hi => by rw [← mul_assoc];exact hn i (mem_range.mp hi)

/-- A direct application to either the physical vertices or their outgoing edges. -/
theorem Moments.weighted (h : Moments L₁ point V)
    (hl : ∀ n, L₁ n ≤ n+1) (hw : Spread p W) :
    Rate p (fun n => ∑ i ∈ range (L₁ n), W n i*V n i) := by
  obtain ⟨k,C,hC,hb⟩ := hw
  apply h.integrate (k := k) _ hC
  filter_upwards [hb,h.nonneg] with n hn hp i hi
  rw [abs_mul,abs_of_nonneg (hp i hi)]
  exact mul_le_mul_of_nonneg_right (hn i (Nat.le_of_lt_succ (hi.trans_le (hl n)))) (hp i hi)

/-- Multiplication of a positive array by an extra polynomially controlled
factor preserves the moment bounds themselves. -/
theorem Moments.polynomial (h : Moments L₁ point V)
    (hl : ∀ n, L₁ n ≤ n+1) (hw : Spread 0 W)
    (he : ∀ᶠ n in atTop, ∀ i, i < L₁ n → Y₁ n i ∈ Set.Icc (0:ℝ) (|W n i| * V n i)) :
    Moments L₁ point Y₁ := by
  obtain ⟨k,C,hC,hb⟩ := hw
  refine ⟨he.mono fun _ hh i hi => (hh i hi).1,fun l => ?_⟩
  obtain ⟨D,hD,hd⟩ := h.bound (l+k)
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [hb,he,hd,h.nonneg] with n hn hm hv hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv hC.le)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have ht := mem_range.mp hi
  have hh := hn i (Nat.le_of_lt_succ (ht.trans_le (hl n)))
  rw [pow_zero,mul_one] at hh
  refine (mul_le_mul_of_nonneg_left ((hm i ht).2.trans
    (mul_le_mul_of_nonneg_right hh (hp i ht))) (pow_pos (weight_pos _) _).le).trans_eq ?_
  rw [pow_add]
  unfold weightAt scaleAt
  ring

/-- A polynomially bounded multiplier on the vertices suffices for a
uniformly bounded scalar weighted sum. -/
theorem Moments.vertices (h : Moments (fun n => n+1) point V) (hw : Spread p W) :
    Rate p (fun n => ∑ i ∈ range (n+1), W n i*V n i) :=
  h.weighted (fun _ => le_rfl) hw

/-- The corresponding estimate on the bonds. -/
theorem Moments.edges (h : Moments id point V) (hw : Spread p W) :
    Rate p (fun n => ∑ i ∈ range n, W n i*V n i) :=
  h.weighted (fun n => Nat.le_succ n) hw

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
