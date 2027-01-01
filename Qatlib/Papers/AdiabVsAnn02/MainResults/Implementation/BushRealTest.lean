/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushPolarForm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted energy on each original physical eigenstate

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

variable {X T₁ W : ℕ → ℝ} {C M : ℝ} {v w : ℝ × ℝ} {u₁ u₂ : ℕ → ℝ × ℝ}
open Matrix

/-- Polarization of the Hamiltonian against a twice-weighted column. -/
theorem PhysicalState.polar (h : PhysicalState n s q u₁) (W : ℕ → ℝ) :
    Coherent.mean (vector n (repeated W u₁+u₁)) (bushHLam n 1 s)-
      Coherent.mean (vector n (repeated W u₁)) (bushHLam n 1 s)-
      Coherent.mean (vector n u₁) (bushHLam n 1 s) = 2*eigen q n s*total n (amplify W u₁) := by
  rw [vector_add,mixed_mean (bushHLam_isHermitian n 1 s),h.2,dotProduct_smul,
    smul_eq_mul,weighted_dot]
  ring

/-- With the normalization of the physical Hamiltonian the only surviving
defect of the eigenstate equation is the exact link charge. -/
theorem PhysicalState.identity (h : PhysicalState n s q u₁) (hs : s < 1)
    (β : ℝ) (W : ℕ → ℝ) :
    form n s β (amplify W u₁) =
      value q n s β*total n (amplify W u₁)+charge n s W u₁ := by
  have ht := polar_form n s β W u₁
  rw [form_eq hs,form_eq hs,form_eq hs] at ht
  have he := h.polar W
  have hm := polar_mass n W u₁
  rw [value]
  simp only [div_eq_mul_inv] at ht ⊢
  linear_combination -(1/2)*ht + (core n)⁻¹/2*he + (β-baseline n s*(core n)⁻¹)/2*hm

/-- Physical squared increments carry a nonnegative, bounded stiffness. -/
theorem conduct_bounds (hs : s ∈ Set.Ioo (0:ℝ) 1) (hi : i < n) :
    0 ≤ conduct n s i ∧ conduct n s i*Oscillator.mesh n^2 ≤ 1 := by
  have hp := mesh_pos n
  rw [conduct,div_mul_cancel₀ _ (sq_pos_of_pos hp).ne']
  refine ⟨div_nonneg (tension_nonneg hs.2.le _ _) (sq_nonneg _),?_⟩
  rw [tension_span]
  have hh := span_le (half_range hi.le)
  have hv : 0 ≤ drive s := div_nonneg (sub_nonneg.mpr hs.2.le) zero_le_two
  have he := mul_le_mul_of_nonneg_left hh hv
  unfold halfSite drive at he
  unfold drive
  linarith only [he,hs.1]

/-- The weighted energy identity gives a uniform control of every physical
chain in the low pair at a fixed upper bound on scaled energy. -/
theorem PhysicalState.chain (h : PhysicalState n s q u₁) (hs : Safe n s β)
    (he : value q n s β+1 ≤ K) :
    ChainState n (point n) (conduct n s) u₁ (Oscillator.mesh n) K := by
  refine ⟨h.1,pow_le_one₀ (core_pos n).le (core_le_one n),?_,
    fun _ hi => conduct_bounds hs.inside hi,?_⟩
  · intro i _
    rw [increment,add_sub_cancel_left,abs_of_pos (mesh_pos n)]
  intro W
  have ht := h.identity hs.inside.2 β W
  rw [form,amplify_total,charge] at ht
  have hh : (∑ i ∈ range (n+1), weightAt (point n i)*(W i^2*mass₂ (u₁ i))) ≤
      (∑ i ∈ range (n+1), layer n s β i (amplify W u₁ i))+
        (∑ i ∈ range (n+1), W i^2*mass₂ (u₁ i)) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hh := hs.diagonal i (amplify W u₁ i)
    rw [amplify,scaled_mass] at hh
    have hw : weightAt (point n i) ≤ weight n s β i+1 := by
      have hq := sq_nonneg (|point n i|-1)
      rw [sub_sq,sq_abs] at hq
      unfold weightAt
      linarith only [hq,sq_nonneg (point n i),hs.confining i (Nat.le_of_lt_succ (mem_range.mp hi))]
    rw [amplify]
    linarith only [hh,mul_le_mul_of_nonneg_right hw
      (mul_nonneg (sq_nonneg (W i)) (mass₂_nonneg (u₁ i)))]
  have hv : 0 ≤ ∑ i ∈ range (n+1), W i^2*mass₂ (u₁ i) :=
    sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (mass₂_nonneg _)
  simp only [conduct,link,amplify] at ht hh ⊢
  linarith only [ht,hh,mul_le_mul_of_nonneg_right he hv]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
