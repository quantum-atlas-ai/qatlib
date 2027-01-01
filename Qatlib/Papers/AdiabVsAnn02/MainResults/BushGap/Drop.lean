/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Locate
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Cut
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rapid change of the actual ground-state problem energy

A normalized trial near the bottom at s controls the cost at a later
parameter. All arguments are variational. No continuous or differentiable
choice of ground eigenvectors is required.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

variable {ε δ : ℝ} {m : ℕ} {x y z v : Site n → ℝ}

private theorem affine (x : Site n → ℝ) (d s δ : ℝ) :
    (1-s)*mean x (bushHLam n d (s+δ)) = (1-(s+δ))*mean x (bushHLam n d s) +
      δ*mean x (bushHP n) := by
  simp only [bushHLam,mean_add,mean_smul]
  ring

/-- A right-hand trial close in energy at the crossing forces the
problem expectation down at the next parameter. -/
theorem later (hs : s ∈ Set.Ico (0:ℝ) 1) (ht : s+δ ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ)
    (hv : Ground (bushHLam n d s) v) (hy : Ground (bushHLam n d (s+δ)) y)
    (hz : (∑ i, z i^2) = 1)
    (he : mean z (bushHLam n d s) ≤ mean v (bushHLam n d s) + δ/64) :
    mean y (bushHP n) ≤ mean z (bushHP n) + 1/64 := by
  have h₁ := mul_le_mul_of_nonneg_left (hy.2 _ hz) (sub_nonneg.mpr hs.2.le)
  rw [affine,affine] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (hv.2 _ hy.1) (sub_nonneg.mpr ht.2)
  have h₃ := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht.2)
  apply le_of_mul_le_mul_left _ hδ
  linarith only [h₁,h₂,h₃,mul_nonneg ht.1 hδ.le]

/-- The cost is the same for every normalized real ground vector
at a common positive root strength. -/
theorem same_cost (hd : 0 < d) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hv : Ground (bushHLam n d s) v) (hx : Ground (bushHLam n d s) x) :
    mean v (bushHP n) = mean x (bushHP n) := by
  obtain ⟨u,_,_,hm,_⟩ := rigid (bushHLam_isHermitian n d s) (size n) (positive n hd hs)
  rw [cost_mean,cost_mean]
  refine sum_congr rfl fun i _ => ?_
  rw [← hm v hv i,hm x hx i]

/-- On a short forward window in the actual interpolation interval,
the mean cost drops by a fixed positive amount for every choice of
the two endpoint ground vectors. -/
theorem cost_drop (hd : 0 < d) (hm : 1 ≤ m) (hn : 8*m ≤ n)
    (hε : ε ∈ Set.Ioc (0:ℝ) (1/128)) (hN : 1 ≤ ε*n)
    (hu : strength n d ≤ (1-128*ε)*n) (hw : 5*(m:ℝ) ≤ n*ε^2)
    (hδ : δ ∈ Set.Ioc (0:ℝ) 1) (hx : n*δ ≤ 1/4)
    (hr : 4*(n:ℝ)*(1-2*ε)^(2*m) ≤ δ/64) :
    ∃ s ∈ Set.Ico (0:ℝ) 1, s+δ ∈ Set.Icc (0:ℝ) 1 ∧ 1/2 ≤ s ∧
      ε * (drive s * n) ≤ 1/64 ∧
      ∀ x y, Ground (bushHLam n d s) x → Ground (bushHLam n d (s+δ)) y →
        1/16 ≤ mean x (bushHP n) - mean y (bushHP n) := by
  obtain ⟨hl,hk,_⟩ := divide_inside hm hn
  obtain ⟨s,hs,v,hv,he,hb,hg⟩ := balance_point hd hl hk
  have hm' := weaken hε.1.le hu
  have hc : ε ∈ Set.Ioc (0:ℝ) (1/4) := ⟨hε.1,by linarith [hε.2]⟩
  have hh := (shift_bound hd hs hm hn hc hw hm'.1 hv he).trans hr
  have hs' : (∑ i, (turn (divide n m) v i)^2) = 1 := by simp only [turn_sq,hv.1]
  have ht := room (by omega) hd hs hm'.2 hδ hx (le_trans
    (hg _ hs' ((turn_dot _ _).trans hb)) hh)
  have hz := split_right hv hb hh
  obtain ⟨hp,h₁,h₂⟩ := locate hd hs hε.1 hN hδ.2 hu hw hv hb hz
  refine ⟨s,hs,ht,h₁,hp,?_⟩
  intro x y h₃ h₄
  have h₅ := later hs ht hδ.1 hv h₄ (split_unit hv.1 hb).2 hz
  rw [same_cost hd ⟨hs.1,hs.2.le⟩ h₃ hv]
  linarith only [h₂,h₅,split_cost hk hv.1 hb]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
