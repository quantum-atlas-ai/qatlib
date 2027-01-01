/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.LogRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A necessary pair of modes for exponentially small gaps
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}

/-- Violation of a cut estimate witnessed at left and right maxima. -/
def Bottleneck (q n : ℕ) (s : ℝ) (x : ℕ → ℝ) (i j k : ℕ) (C : ℝ) :=
  Mode q n s x ∧ j ≤ n ∧ (i ≤ k ∧ k < j) ∧
    (i = k ∨ Peak n x i) ∧ (j = k+1 ∨ Peak n x j) ∧
    C*flux n s x k < (x i*x j)^2

/-- Small physical gap forces some cut with a sufficiently large ratio.
The witnesses can be chosen as maxima on the two sides. -/
theorem bottleneck_exists (hn : 4 ≤ n) (hq : 3 ≤ q) (hs : s ∈ Set.Ico (0:ℝ) 1)
    {C : ℝ} (hC : 0 ≤ C) (hg : 4*(n:ℝ)^4*C*symGapAt q n s < 1) :
    ∃ x i j k, Bottleneck q n s x i j k C := by
  have he : ¬∀ x, Mode q n s x → Controlled n s x C :=
    fun h => hg.not_ge (poincare hn hq hs hC h)
  unfold Controlled at he
  push Not at he
  obtain ⟨x,h,k,hk,u,v,hu,hv,hv',hh⟩ := he
  obtain ⟨i,hi,hi',h₁⟩ := left_max x hk
  obtain ⟨j,hj,hj',hj'',h₂⟩ := right_max x hk
  refine ⟨x,i,j,k,h,hj,⟨hi,hj'⟩,hi',hj'',hh.trans_le ?_⟩
  have ha := (h.pos (hu.trans hk.le)).le
  have hb := (h.pos hv').le
  exact pow_le_pow_left₀ (mul_nonneg ha hb)
    (mul_le_mul (h₁ u hu) (h₂ v hv hv') hb (h.pos (hi.trans hk.le)).le) 2

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
