/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Canonical path lower bound on the first ordered gap
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}

variable {C g : ℝ} {y : ℕ → ℝ}

/-- An orthogonal test of unit norm must spend energy on some edge.
The polynomial cost is explicit and independent of the time. -/
theorem Mode.variance (h : Mode q n s x) (hy : ∑ i, (clip n y i)^2 = 1)
    (ho : clip n x ⬝ᵥ clip n y = 0)
    (hg : mean (clip n y) (symH q n s)-mean (clip n x) (symH q n s) = g)
    (hc : Controlled n s x C) (hC : 0 ≤ C) :
    1 ≤ 4*(n:ℝ)^4*C*g := by
  have hp : 0 ≤ g := hg ▸ sub_nonneg.mpr (h.ground.2 _ hy)
  have hh (i j : Fin (n+1)) :
      (clip n y i*clip n x j-clip n x i*clip n y j)^2 ≤ (n:ℝ)^2*(C*(2*g)) := by
    change (y i.val*x j.val-x i.val*y j.val)^2 ≤ _
    rcases le_total i.val j.val with he|he
    · exact h.two_sites hy hg hp hc hC he (Nat.le_of_lt_succ j.isLt)
    rw [sub_sq_comm,mul_comm (x i.val),mul_comm (y i.val)]
    exact h.two_sites hy hg hp hc hC he (Nat.le_of_lt_succ i.isLt)
  have h₁ := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => hh i j
  rw [minors h.ground.1 hy,ho] at h₁
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at h₁
  have hn : (4:ℝ) ≤ n := by exact_mod_cast h.1
  have h₂ : ((n:ℝ)+1)^2 ≤ (2*n)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hn]) _
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (n:ℝ)^2*(C*(2*g)))]

/-- Apply the path bound to the true physical pair, without an extra hypothesis
on the ground vector chosen by a caller. -/
theorem poincare (hn : 4 ≤ n) (hq : 3 ≤ q) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hC : 0 ≤ C) (hc : ∀ x, Mode q n s x → Controlled n s x C) :
    1 ≤ 4*(n:ℝ)^4*C*symGapAt q n s := by
  obtain ⟨v,w,hx,hg,he,hy,ho,hh⟩ := positive_pair hn hq hs.2
  obtain ⟨x,rfl⟩ := StrongField.extend_clip v
  obtain ⟨y,rfl⟩ := StrongField.extend_clip w
  have hm : Mode q n s x := ⟨hn,hq,hs,fun i hi => hx ⟨i,by omega⟩,hg,he⟩
  exact hm.variance hy ho hh (hc _ hm) hC

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
