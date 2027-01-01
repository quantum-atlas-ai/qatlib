/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Tolls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform lower bound in the terminal window of the strong-field path

A comparison on the full orthogonal complement of the target gives the
second ordered level. The competing state has a uniform root and all
ordinary bits on. The estimate also holds at multiplier one.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Matrix Coherent Tunneling BushGap Finset
variable {n : ℕ} {d s : ℝ}

variable {m : ℕ}

/-- Separate the common kinetic shift, the within-layer interactions
and the two nearest-neighbor spin terms. -/
theorem form (d s : ℝ) (v : Site n → ℝ) :
    mean v (bushHLam n d s) =
      drive s * n * (∑ z, (v z)^2) +
        (∑ i, localCost d s i (v (0,i)) (v (1,i))) -
        (1-s)*(mean (branch v 0) (spinSx n) + mean (branch v 1) (spinSx n)) := by
  have he : mean v (bushHP n) =
      ∑ i : Fin (n+1), (((n:ℝ)-i.val) * (v (0,i))^2 + (v (1,i))^2) := by
    rw [cost_mean,Fintype.sum_prod_type,Fin.sum_univ_two,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp [price,bushCost,mul_comm]
  rw [bushHLam,mean_add,mean_smul,mean_smul,driver_mean,he,Inertia.driver,Inertia.driver,
    ← branch_mass v]
  simp only [localCost,sum_add_distrib,← mul_sum,coupling,drive]
  ring

/-- Orthogonality to the target forces a uniform lower bound on
the full real quadratic form with no normalization requirement. -/
theorem perpendicular (hd : 1 ≤ d) (hs : s ∈ Set.Icc (1/2:ℝ) 1)
    (hm : 16 * coupling n d s ^ 2 ≤ m) (hu : drive s^2*n*(m+1:ℝ) ≤ 1/256)
    (v : Site n → ℝ) (hv : finish n ⬝ᵥ v = 0) :
    (drive s*n+s-1/8) * (∑ i, v i^2) ≤ mean v (bushHLam n d s) := by
  have he : v (target n) = 0 := by simpa [finish,dotProduct,Pi.single_apply] using hv
  have ht (i : Fin (n+1)) (h : i.val = n) : v (0,i) = 0 := by
    rw [show i = Fin.last n from Fin.ext h]
    exact he
  let f (i : Fin (n+1)) := (v (0,i))^2 + (v (1,i))^2
  have hf : ∑ z, v z^2 = ∑ i, f i := by
    rw [Fintype.sum_prod_type,Fin.sum_univ_two,← sum_add_distrib]
  have hh := sum_le_sum (s := univ) fun i _ =>
    local_lower (zero_le_one.trans hd) hs hm i (v (0,i)) (v (1,i)) (ht i)
  have hx : (1-s)*(mean (branch v 0) (spinSx n) + mean (branch v 1) (spinSx n)) ≤
      2 * ∑ i, toll m d s i * f i := by
    rw [mul_add]
    refine (add_le_add (transverse_toll hd hs.2 hu _) (transverse_toll hd hs.2 hu _)).trans_eq ?_
    simp only [f,branch,mul_add,sum_add_distrib]
  change (∑ i, (s-1/8+2*toll m d s i)*f i) ≤ _ at hh
  simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum] at hh
  rw [form,hf]
  linarith only [hh,hx]

/-- Finite bound on the true ordered gap for all layers satisfying
the two cutoff inequalities. -/
theorem terminal (hd : 1 ≤ d) (hs : s ∈ Set.Icc (3/4:ℝ) 1)
    (hm : 16 * coupling n d s ^ 2 ≤ m) (hu : drive s^2*n*(m+1:ℝ) ≤ 1/256) :
    1/4 ≤ bushLamGapAt n d s := by
  obtain ⟨x,hx,_⟩ := separated (bushHLam_isHermitian n d s) (size n)
  have h₀ : s ∈ Set.Icc (1/2:ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
  have h₁ := QuantumSpike.second_level (bushHLam_isHermitian n d s) (size n)
    (finish n) _ (perpendicular hd h₀ hm hu) hx
  change _ ≤ mean x (bushHLam n d s) + bushLamGapAt n d s at h₁
  linarith only [ground_last hx,h₁,hs.1]

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
