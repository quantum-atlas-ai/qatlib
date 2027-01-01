/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Band
public import Qatlib.Papers.QAOACSP16.MainResults.Section.LocalDeviation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite approximation for the smoothed sign correlation

Deleting a coordinate gives an independent point at which to expand.
Two uniform errors, each at most two per label, then suffice to move
the derivative back to the full sum.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Smooth

open Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

private theorem scalar {a b c T : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hT : 0 ≤ T) (x : ℝ) :
    |(a*(ramp T (b+x)-ramp T x) - a*b*slope T x) +
      (c*slope T x - c*slope T (b+x))| ≤ 4 := by
  rw [show a*(ramp T (b+x)-ramp T x) - a*b*slope T x =
    a*(ramp T (b+x)-ramp T x - slope T x*((b+x)-x)) by ring,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₁ := remainder hT (b+x) x
  have h₂ := lipschitz T x (b+x)
  rw [abs_sub_comm x (b+x),add_sub_cancel_right] at h₂
  have h₃ := (mul_le_of_le_one_left (abs_nonneg _) ha).trans h₁
  have h₄ := (mul_le_of_le_one_left (abs_nonneg _) hc).trans h₂
  have h₅ := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,one_pow] at h₅
  linarith only [h₃,h₄,h₅,hb]

variable {P : Type} [Fintype P] [DecidableEq P] {m : ℕ}
variable (p : Fin m → FinDist P) (u z : Fin m → P → ℝ) (S : Finset (Fin m))
variable (hu : ∀ i, (p i).expect (u i) = 0)
variable (ha : ∀ i t, |u i t| ≤ 1) (hb : ∀ i t, |z i t| ≤ 1) {T : ℝ} (hT : 0 ≤ T)
include hu ha hb hT

/-- A single-coordinate expansion, allowing dependence between u and z
at that coordinate. -/
theorem piece_error {i : Fin m} (hi : i ∈ S) :
    |piece p u z S (ramp T) i -
      (p i).expect (fun t => u i t*z i t) * test p z S (slope T)| ≤ 4 := by
  let c := (p i).expect (fun t => u i t*z i t)
  have hc : |c| ≤ 1 := by
    refine Fixed.bound (p i) fun t => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb i t)).trans (ha i t)
  let X := subtotal z S
  let R := subtotal z (S.erase i)
  have h (ω : Fin m → P) :
      |(u i (ω i)*(ramp T (X ω)-ramp T (R ω)) -
        u i (ω i)*z i (ω i)*slope T (R ω)) + (c*slope T (R ω) - c*slope T (X ω))| ≤ 4 := by
    rw [show X ω = z i (ω i) + R ω from rebuild z S hi ω]
    exact scalar (ha i _) (hb i _) hc hT _
  have hh := Fixed.bound (independentSampleLaw p) h
  unfold X R at hh
  rw [Avg.add,Avg.sub,Avg.sub,Avg.mul,Avg.mul,← difference p u z S i (hu i),
    fresh p z S i (fun t => u i t * z i t) (slope T)] at hh
  unfold test c at *
  rw [sub_add_sub_cancel] at hh
  exact hh

/-- Error at most four times the number of selected labels. -/
theorem expansion :
    |score p u z S (ramp T) - pairing p u z S * test p z S (slope T)| ≤ 4*S.card := by
  rw [pieces,pairing,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i hi => piece_error p u z S hu ha hb hT hi).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

end Qatlib.Papers.QAOACSP16.MainResults.Smooth
