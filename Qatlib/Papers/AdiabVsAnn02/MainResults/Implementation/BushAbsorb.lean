/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushCommute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Absorbing the far occupation tail in the weighted energy identity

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

/-- A higher moment controlled by a lower one gives an absolute bound
when the underlying mass is at most one. -/
theorem absorb (w v : ℕ → ℝ) {C : ℝ} (hC : 0 < C)
    (hw : ∀ i, i ≤ n → 0 ≤ w i) (hv : ∀ i, i ≤ n → 0 ≤ v i)
    (h₁ : (∑ i ∈ range (n+1), v i) ≤ 1)
    (he : (∑ i ∈ range (n+1), w i*(w i^k*v i)) ≤ C*∑ i ∈ range (n+1), w i^k*v i) :
    (∑ i ∈ range (n+1), w i^k*v i) ≤ 2*(2*C)^k := by
  have ht (i : ℕ) (hi : i ∈ range (n+1)) :
      2*C*(w i^k*v i) ≤ 2*C*(2*C)^k*v i+w i*(w i^k*v i) := by
    have hh := Nat.le_of_lt_succ (mem_range.mp hi)
    have hp := hw i hh
    have hm := hv i hh
    rcases le_total (w i) (2*C) with h|h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [mul_assoc (2*C) ((2*C)^k)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp h k) hm)
        (by positivity)
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right h (by positivity))
  have hh := sum_le_sum ht
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hh
  apply le_of_mul_le_mul_left _ hC
  linarith only [hh,he,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*C*(2*C)^k)]

/-- The uniform commutator bound and linear confinement control the next
occupation moment by the present one. -/
theorem raised_ratio (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n a (P : Doublet n a) q (f : ℕ → ℝ),
    Regular P → Dual n f (P.vec q) → Short (n+1) f →
    weighted n mark (raised k f) ≤ C*mass₁ n (raised k f) := by
  obtain ⟨C,hC,h⟩ := commute k
  refine ⟨3*(2+C),by positivity,fun n a P q f hr hd hs => ?_⟩
  have ht := (abs_le.mp (h n a f hr.band hs)).2
  have he : dot n (raised k (raised k f)) f = mass₁ n (raised k f) := by
    rw [dot,mass₁]
    refine sum_congr rfl fun _ _ => ?_
    unfold raised
    ring
  rw [act_weak hd (P.state q),he] at ht
  have hm := mass_nn n (raised k f)
  linarith only [ht,act_ge hr.band n (raised k f),hm,mul_nonneg hC.le hm,
    mul_le_mul_of_nonneg_right (hr.ceiling q) hm]

/-- Uniform finite moments of every order, including both low levels and
all detunings in the band. -/
theorem raised_bound (k : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ n a (P : Doublet n a) q (f : ℕ → ℝ),
    Regular P → Dual n f (P.vec q) → Short (n+1) f → mass₁ n (raised k f) ≤ B^2 := by
  obtain ⟨C,hC,h⟩ := raised_ratio k
  refine ⟨2*(2*C)^k,by positivity,fun n a P q f hr hd hs => ?_⟩
  have hm := h n a P q f hr hd hs
  have hu : mass₁ n f = 1 := hd.mass.symm.trans (P.unit q)
  have he (i : ℕ) : raised k f i^2 = mark i^(k*2)*f i^2 := by rw [raised,mul_pow,pow_mul]
  simp only [weighted,mass₁,he] at hm ⊢
  have ht := absorb mark (fun i => f i^2) hC (fun i _ => (mark_pos i).le)
    (fun _ _ => sq_nonneg _) hu.le hm
  refine ht.trans ?_
  rw [pow_mul]
  linarith only [sq_nonneg ((2*C)^k)]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
