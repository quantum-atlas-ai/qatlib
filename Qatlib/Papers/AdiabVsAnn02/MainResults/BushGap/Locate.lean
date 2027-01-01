/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Right
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The cost of the high-weight trial at a crossing

Two upper trials and the support bound on the right force the crossing
to occur near the final parameter. The problem expectation of the right
restriction is then bounded away from one, uniformly in the field.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

variable {ε δ : ℝ} {m : ℕ}

/-- A convenient weakening of the field margin for the strip argument. -/
theorem weaken (hε : 0 ≤ ε) (hu : strength n d ≤ (1-128*ε)*n) :
    strength n d ≤ (1-4*ε)*n ∧ strength n d ≤ n := by
  have hh := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) n)
  constructor <;> linarith

/-- At a balanced low-energy split, the right trial has mean cost
at most three quarters. The remaining driver scale is bounded in
terms of the fixed margin alone. -/
theorem locate (hd : 0 < d) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hε : 0 < ε) (hN : 1 ≤ ε*n) (hδ : δ ≤ 1)
    (hu : strength n d ≤ (1-128*ε)*n) (hw : 5*(m:ℝ) ≤ n*ε^2)
    {v : Site n → ℝ} (hv : Ground (bushHLam n d s) v) (hb : diff (divide n m) v = 0)
    (he : mean (right (divide n m) v) (bushHLam n d s) ≤
      mean v (bushHLam n d s) + δ/64) :
    ε * (drive s * n) ≤ 1/64 ∧ 1/2 ≤ s ∧
      mean (right (divide n m) v) (bushHP n) ≤ 3/4 := by
  let z := right (divide n m) v
  have hz : (∑ i, z i ^ 2) = 1 := (split_unit hv.1 hb).2
  have hp : 0 ≤ drive s := (half_pos (sub_pos.mpr hs.2)).le
  have h₁ : (1-2*ε)*(drive s*n) + s*mean z (bushHP n) ≤
      mean v (bushHLam n d s)+δ/64 := by
    refine le_trans ?_ he
    change _ ≤ mean z (bushHLam n d s)
    rw [bushHLam,mean_add,mean_smul,mean_smul]
    have hr := driver_right hd.le hε.le hw (v := v) hz
    change (1/2-ε)*n ≤ mean z (bushH0Lam n d) at hr
    unfold drive
    linarith only [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hs.2.le)]
  have h₂ := (ground_upper hv).trans
    (add_le_add (mul_le_mul_of_nonneg_left hu hp) le_rfl)
  have h₃ : 0 ≤ s*mean z (bushHP n) := by
    rw [cost_mean]
    exact mul_nonneg hs.1 (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (price_nonneg i))
  have ht : ε*(drive s*n) ≤ 1/64 := by linarith only [h₁,h₂,h₃,hδ,hs.2]
  have hl : 1/2 ≤ s := by
    have hh := mul_le_mul_of_nonneg_left hN hp
    unfold drive at ht hh
    linarith
  refine ⟨ht,hl,?_⟩
  change mean z (bushHP n) ≤ _
  apply le_of_mul_le_mul_left _ (by linarith : 0 < s)
  linarith only [ht,h₁,hl,hδ,ground_last hv]

/-- The exponentially narrow forward window stays in the physical
interval, since an extremely small gap excludes the terminal region. -/
theorem room (hn : 1 ≤ n) (hd : 0 < d) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hu : strength n d ≤ n) (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hx : n*δ ≤ 1/4)
    (hg : bushLamGapAt n d s ≤ δ/64) :
    s+δ ∈ Set.Icc (0:ℝ) 1 := by
  have ht : 1/8 < drive s*n := by
    by_contra! h
    linarith only [hg,hδ.2,terminal_bound hn hd.le hu ⟨hs.1,hs.2.le⟩ h]
  refine ⟨add_nonneg hs.1 hδ.1.le,?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  unfold drive at ht
  linarith only [ht,hx]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
