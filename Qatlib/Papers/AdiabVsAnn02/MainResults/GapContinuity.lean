/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.OrderedPair
public import Qatlib.Papers.AdiabVsAnn02.MainResults.SymmetricDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Continuity of the ordered gap at every finite dimension

Two variational comparisons bound the gap perturbation in terms
of individual matrix entries. The endpoint and crossing arguments
use the same gap with eigenvalues ordered with multiplicities.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Matrix Finset Coherent Filter
open scoped Topology
variable {ι : Type} [Fintype ι] {A B : Matrix ι ι ℝ}

/-- Perturbation of the energy of any real unit vector. -/
theorem mean_difference (A B : Matrix ι ι ℝ) {x : ι → ℝ} (hx : ∑ i, (x i)^2 = 1) :
    |mean x A-mean x B| ≤ ∑ i, ∑ j, |A i j-B i j| := by
  simp only [mean,mulVec,dotProduct,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (component_bound hx i)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (component_bound hx j))

variable [DecidableEq ι]

private theorem compare_gap (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : 2 ≤ Fintype.card ι) {d : ℝ}
    (hd : ∀ x : ι → ℝ, (∑ i, (x i)^2) = 1 → |mean x A-mean x B| ≤ d) :
    lowTwoGapD A ha - lowTwoGapD B hb ≤ 4*d := by
  obtain ⟨z,hz,_⟩ := separated ha hc
  obtain ⟨x,y,hx,hy,ho,_,he⟩ := ground_pair hb hc
  linarith only [pair_bound ha hc hz hx.1 hy ho,
    (abs_le.mp (hd x hx.1)).2,(abs_le.mp (hd y hy)).2,
    (abs_le.mp (hd z hz.1)).1,hx.2 z hz.1,mean_of_eigen he hy]

/-- A dimension-independent entrywise perturbation estimate for the
difference between the two lowest eigenvalues. -/
theorem gap_difference (ha : A.IsHermitian) (hb : B.IsHermitian) :
    |lowTwoGapD A ha - lowTwoGapD B hb| ≤ 4*∑ i, ∑ j, |A i j-B i j| := by
  by_cases hc : 2 ≤ Fintype.card ι
  · apply abs_sub_le_iff.mpr
    refine ⟨compare_gap ha hb hc (fun _ hx => mean_difference A B hx),
      compare_gap hb ha hc (fun _ hx => ?_)⟩
    rw [abs_sub_comm]
    exact mean_difference A B hx
  · simp only [lowTwoGapD,dite_eq_right hc,sub_self,abs_zero]
    positivity

/-- Entrywise continuity of a real Hermitian family implies continuity
of its ordered gap, even at a multiple eigenvalue. -/
theorem continuous_gap {H : ℝ → Matrix ι ι ℝ} (hh : ∀ s, (H s).IsHermitian)
    (hc : ∀ i j, Continuous (fun s => H s i j)) :
    Continuous (fun s => lowTwoGapD (H s) (hh s)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_iff_dist_tendsto_zero.mpr
  let f := fun t => 4*∑ i, ∑ j, |H t i j-H s i j|
  have hf : Continuous f := by
    unfold f
    exact continuous_const.mul (continuous_finsetSum _ (fun i _ =>
      continuous_finsetSum _ (fun j _ => ((hc i j).sub continuous_const).abs)))
  have ht : Tendsto f (𝓝 s) (𝓝 0) := by
    have hz : f s = 0 := by simp [f]
    exact hz ▸ hf.tendsto s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) (fun t => ?_)
  rw [Real.dist_eq]
  exact gap_difference (hh t) (hh s)

/-- A continuous real-valued path on the compact interpolation interval
attains its infimum. -/
theorem attains {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, f s = sInf (f '' Set.Icc (0:ℝ) 1) := by
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) hf.continuousOn
  have he : IsLeast (f '' Set.Icc (0:ℝ) 1) (f s) := by
    refine ⟨⟨s,hs,rfl⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hm ht
  exact ⟨s,hs,he.csInf_eq.symm⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
