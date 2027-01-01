/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Triple.ZeroGap
public import Qatlib.Papers.AdiabVsAnn02.MainResults.ChainPositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A boundary condition for the asserted extension to general profiles

The quantum conclusion here uses the two lowest ordered levels and the
whole path of Eq. (7). It does not address the splitting at a prescribed
interior coexistence parameter.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Triple

open Annealing Finset Matrix Coherent Tunneling

namespace Example
variable {n w : ℕ} {u d s : ℝ}

open WeightSector Filter

/-- With a positive driver the ordered gap is strictly positive
before the terminal point. -/
theorem before (hn : 0 < n) (hd : 0 < d) (hs : s < 1) : 0 < gap n d s := by
  have hp : 0 < 1-s := sub_pos.mpr hs
  have ho (i j : Fin (n+1)) (hij : i ≠ j) :
      reduced n (cost n) d s i j = (1-s)*(d*unitDriver n i j) := by
    rw [reduced,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,
      diagonal_apply_ne _ hij]
    simp
  apply chain_positive (herm n d s) hn
  · intro i j hij
    rw [ho i j hij]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le
      (mul_nonpos_of_nonneg_of_nonpos hd.le (driver_off n i j hij))
  · intro i
    have hij : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
    rw [ho _ _ hij]
    exact mul_neg_of_pos_of_neg hp (mul_neg_of_pos_of_neg hd (driver_step i))

/-- The gap tends continuously to zero through nondegenerate levels. -/
theorem gap_continuous (n : ℕ) (d : ℝ) : Continuous (gap n d) := by
  refine continuous_gap (herm n d) (fun i j => ?_)
  simp only [reduced,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

/-- Discarding the single endpoint still leaves arbitrarily small
positive gaps at each fixed nonempty size. -/
theorem arbitrarily_small (hn : 0 < n) (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, 0 < gap n d s ∧ gap n d s < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (gap n d) 1 from (gap_continuous n d).continuousAt) ε he
  let a := min (δ/2) (1/2)
  have hp : 0 < a := lt_min (half_pos hδ) (by norm_num)
  have hu : a < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have ht : 0 < 1-a := by linarith only [show a ≤ 1/2 from min_le_right _ _]
  have hl : 1-a < 1 := sub_lt_self _ hp
  refine ⟨1-a,⟨ht,hl⟩,before hn hd hl,?_⟩
  have hg := h (show dist (1-a) (1:ℝ) < δ by
    rw [Real.dist_eq,show 1-a-1 = -a by ring,abs_neg,abs_of_pos hp]
    exact hu)
  rw [Real.dist_eq,zero_gap hn d,sub_zero,abs_of_pos (before hn hd hl)] at hg
  exact hg

/-- The minimum in Eq. (7) for the actual weight Hamiltonian. -/
def minimum (n : ℕ) (d : ℝ) := sInf (gap n d '' Set.Icc (0:ℝ) 1)

/-- Exact zero for the entire closed interpolation at every positive size. -/
theorem minimum_zero (hn : 0 < n) (d : ℝ) : minimum n d = 0 := by
  have h : IsLeast (gap n d '' Set.Icc (0:ℝ) 1) 0 := by
    refine ⟨⟨1,Set.right_mem_Icc.mpr zero_le_one,zero_gap hn d⟩,?_⟩
    rintro _ ⟨s,_,rfl⟩
    exact lowTwoGapD_nonneg _ _
  exact h.csInf_eq

/-- This profile has no positive lower exponential scale, even with an
arbitrary positive prefactor depending on size and a varying driver. -/
theorem no_scale (driver prefactor : ℕ → ℝ) (hp : ∀ᶠ n in atTop, 0 < prefactor n)
    (S : ℝ) : ¬∀ᶠ n in atTop, prefactor n*Real.exp (-S*n) ≤ minimum n (driver n) := by
  intro h
  obtain ⟨n,hn,h₀,h₁⟩ := ((eventually_gt_atTop 0).and (hp.and h)).exists
  rw [minimum_zero hn] at h₁
  exact (mul_pos h₀ (Real.exp_pos _)).not_ge h₁

end Example

end Qatlib.Papers.AdiabVsAnn02.MainResults.Triple
