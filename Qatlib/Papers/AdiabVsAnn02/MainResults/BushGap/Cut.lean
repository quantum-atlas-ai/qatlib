/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Sign
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Decay
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite upper bound for the weak-root minimum

At a balanced parameter the signed ground state is an orthogonal competitor.
Both root components on both edges satisfy the same decay bound. No level
spacing is inferred from the mean-field potential alone.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

variable {ε : ℝ} {m : ℕ}

/-- The signed trial pays only two exponentially small edge terms. -/
theorem shift_bound (hd : 0 < d) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hm : 1 ≤ m) (hn : 8*m ≤ n) (hε : ε ∈ Set.Ioc (0:ℝ) (1/4))
    (hw : 5*(m:ℝ) ≤ n*ε^2) (hu : strength n d ≤ (1-4*ε)*n)
    {v : Site n → ℝ} (hv : Ground (bushHLam n d s) v)
    (he : bushHLam n d s *ᵥ v = mean v (bushHLam n d s) • v) :
    mean (turn (divide n m) v) (bushHLam n d s) - mean v (bushHLam n d s) ≤
      4*(n:ℝ)*(1-2*ε)^(2*m) := by
  obtain ⟨_,hk,h₁,h₂⟩ := divide_inside hm hn
  let k : Fin n := ⟨divide n m,hk⟩
  have hp : 0 ≤ 1-2*ε := by linarith [hε.2]
  have hb (a : Fin 2) :
      v (a,k.castSucc) * v (a,k.succ) ≤ (1-2*ε)^(2*m) := by
    have hl := damp hd hs hn hε hw hu he hv.1 (ground_upper hv) m a k.castSucc h₁
    have hr := damp hd hs hn hε hw hu he hv.1 (ground_upper hv) m a k.succ h₂
    refine (le_abs_self _).trans ?_
    rw [abs_mul,two_mul m,pow_add]
    exact mul_le_mul hl hr (abs_nonneg _) (pow_nonneg hp _)
  have h₀ : 0 ≤ 2*(1-s)*edge n k.val :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs.2.le)) (Real.sqrt_nonneg _)
  rw [turn_energy k]
  refine (mul_le_mul_of_nonneg_left (add_le_add (hb 0) (hb 1)) h₀).trans ?_
  have hx : (1-s)*edge n k.val ≤ n :=
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) (sub_le_self _ hs.1)).trans (edge_range k.isLt).2
  linarith only [mul_le_mul_of_nonneg_right hx (pow_nonneg hp (2*m))]

/-- A point of the actual finite interval has an exponentially small
ordered gap under a fixed margin below the total leaf strength. -/
theorem finite_crossing (hd : 0 < d) (hm : 1 ≤ m) (hn : 8*m ≤ n)
    (hε : ε ∈ Set.Ioc (0:ℝ) (1/4)) (hw : 5*(m:ℝ) ≤ n*ε^2)
    (hu : strength n d ≤ (1-4*ε)*n) :
    ∃ s ∈ Set.Ico (0:ℝ) 1, bushLamGapAt n d s ≤ 4*(n:ℝ)*(1-2*ε)^(2*m) := by
  obtain ⟨hl,hr,_⟩ := divide_inside hm hn
  obtain ⟨s,hs,u,hg,he,hb,hv⟩ := balance_point hd hl hr
  have hm' : (∑ z, (turn (divide n m) u z)^2) = 1 := by simp only [turn_sq,hg.1]
  have ht := hv _ hm' ((turn_dot _ _).trans hb)
  exact ⟨s,hs,ht.trans (shift_bound hd hs hm hn hε hw hu hg he)⟩

/-- The minimum itself inherits the finite estimate. -/
theorem upper (hd : 0 < d) (hm : 1 ≤ m) (hn : 8*m ≤ n)
    (hε : ε ∈ Set.Ioc (0:ℝ) (1/4)) (hw : 5*(m:ℝ) ≤ n*ε^2)
    (hu : strength n d ≤ (1-4*ε)*n) :
    bushLamGap n d ≤ 4*(n:ℝ)*(1-2*ε)^(2*m) := by
  obtain ⟨s,hs,he⟩ := finite_crossing hd hm hn hε hw hu
  exact (minimum_le n d ⟨hs.1,hs.2.le⟩).trans he

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
