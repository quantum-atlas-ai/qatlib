/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Projected
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.FullEvolution
public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Physical full-space ground energies from the two-chain sector

The positive sector eigenvector has a positive component on every bit
string after expansion. The ground-state transform proves optimality over
the full space. This identifies the ground energy without assuming any
ordering of the other symmetry sectors.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

open Annealing

/-- All full-basis transitions have the required off-diagonal sign. -/
theorem full_sign (n : ℕ) (hd : 0 ≤ d) (hs : s ≤ 1) : OffNonpos (fullMatrix n d s) := by
  rintro ⟨a,z⟩ ⟨b,y⟩ h
  have hp := sub_nonneg.mpr hs
  by_cases hr : a = b
  · subst b
    have hz : z ≠ y := fun hy => h (by rw [hy])
    have he : 0 ≤ WeightSector.transverse n z y := by
      simp only [WeightSector.transverse,Matrix.of_apply]
      exact sum_nonneg fun i _ => by split <;> simp
    simp only [fullMatrix,blocks,WeightSector.full,WeightSector.diagonalCost,WeightSector.driver,
      Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul,ite_eq_right hz,
      one_smul,one_apply_ne hz,diagonal_apply_ne _ hz,mul_zero,zero_add,ite_true,add_zero,zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos hp (neg_nonpos.mpr (by positivity))
  · have hh : 0 ≤ strength n d := by unfold strength; positivity
    simp only [fullMatrix,blocks,Matrix.smul_apply,smul_eq_mul,bushBitA,ite_eq_right hr,add_zero]
    split
    · rw [mul_one]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp hh) (by norm_num)
    · simp

/-- Every positive layer vector expands to a strictly positive
amplitude at every individual bit string. -/
theorem expand_pos {x : Site n → ℝ} (hx : ∀ i, 0 < x i) (z : FullSite n) :
    0 < (matrix n *ᵥ x) z := by
  rcases z with ⟨a,z⟩
  have he : (matrix n *ᵥ x) (a,z) = (WeightSector.basis n *ᵥ branch x a) z := by
    unfold mulVec dotProduct
    rw [Fintype.sum_prod_type]
    simp [matrix,both,branch]
  rw [he,WeightSector.expand]
  have hh := Nat.choose_pos (weight_le z)
  exact mul_pos (by positivity) (hx _)

/-- A positive sector minimizer is a minimizer among all bit
amplitudes, including nonsymmetric ones. -/
theorem lift_ground (hd : 0 ≤ d) (hs : s ≤ 1)
    {x : Site n → ℝ} (hx : ∀ i, 0 < x i) (hg : Ground (bushHLam n d s) x) :
    Ground (fullMatrix n d s) (matrix n *ᵥ x) := by
  let E := mean x (bushHLam n d s)
  let u := matrix n *ᵥ x
  have hu := expand_pos hx
  have he : bushHLam n d s *ᵥ x = E • x :=
    ground_eigen (bushHLam_isHermitian _ _ _) hg (by rw [hg.1,mul_one])
  have hf : fullMatrix n d s *ᵥ u = E • u := by
    unfold u
    rw [mulVec_mulVec,matrix,intertwine,← mulVec_mulVec,he,mulVec_smul]
  have hh := full_hermitian n d s
  have hr := expand_trial d s x
  refine ⟨hr.1.trans hg.1,?_⟩
  intro y hy
  have hp (i j : FullSite n) : 0 ≤ formTerm (fullMatrix n d s) u y i j := by
    by_cases h : i = j
    · simp [formTerm,h]
    have hh' := neg_nonneg.mpr (full_sign n hd hs i j h)
    have ha : 0 < u i := hu i
    have hb : 0 < u j := hu j
    unfold formTerm
    positivity
  have ht := sum_nonneg (s := univ) fun i _ => sum_nonneg (s := univ) fun j _ => hp i j
  rw [ground_form hh hu hf y,hy,mul_one] at ht
  rw [hr.2]
  change E ≤ _
  linarith

/-- Uniform physical amplitudes are genuinely a ground state of
the full driver. -/
theorem starts (n : ℕ) (hd : 0 ≤ d) :
    ∃ v : FullSite n → ℝ, ket v = flat n ∧ Ground (fullMatrix n d 0) v := by
  have hp (z : Site n) : 0 < uniform n z := by
    have hh := Nat.choose_pos (Nat.le_of_lt_succ z.2.isLt)
    rw [uniform,Coherent.state,amplitude,show Real.pi/2/2 = Real.pi/4 by ring,
      Real.sin_pi_div_four,Real.cos_pi_div_four]
    positivity
  exact ⟨matrix n *ᵥ uniform n,(expand_ket _).symm.trans (flat_eq n),
    lift_ground hd zero_le_one hp (uniform_ground _ hd)⟩

/-- The full and reduced paths have a common attainable lowest
energy at every parameter before the terminal point. -/
theorem common_ground (n : ℕ) (hd : 0 < d) (hs : s ∈ Set.Ico (0:ℝ) 1) :
    ∃ x : Site n → ℝ, Ground (bushHLam n d s) x ∧
      Ground (fullMatrix n d s) (matrix n *ᵥ x) ∧
      mean (matrix n *ᵥ x) (fullMatrix n d s) = mean x (bushHLam n d s) := by
  obtain ⟨x,_,hx,hg,_⟩ := pair n hd hs
  exact ⟨x,hg,lift_ground hd.le hs.2.le hx hg,(expand_trial d s x).2⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
