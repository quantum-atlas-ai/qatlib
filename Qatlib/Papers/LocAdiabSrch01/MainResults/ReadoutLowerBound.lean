/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.Optimality.OverlapDynamics
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic

@[expose] public section

/-!
# Adiabatic search lower bound from computational-basis readout

For each marked item, the Born probability of reading that item bounds the norm of the
component orthogonal to its basis vector. Summing the resulting pairwise distinguishability
bound supplies the final-state premise in the Appendix of [RolandCerf2002].
-/

open scoped BigOperators InnerProductSpace

namespace Qatlib.Papers.LocAdiabSrch01.MainResults

open Qatlib.Concepts.QueryComplexity.ContinuousAdv
open Qatlib.Papers.LocAdiabSrch01.MainResults.Optimality

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Squared overlap with the selected basis vector is the probability of its outcome. -/
noncomputable def markedReadout (b : OrthonormalBasis ι ℂ V) (m : ι) (u : V) : ℝ :=
  ‖⟪b m, u⟫_ℂ‖ ^ 2

/-- A unit state with failure probability at most `δ` is within `√δ` of its
projection on the selected basis vector. -/
private theorem residual_le (b : OrthonormalBasis ι ℂ V) (m : ι) (u : V) (δ : ℝ)
    (hu : ‖u‖ = 1) (hp : 1 - δ ≤ markedReadout b m u) :
    ‖u - ⟪b m, u⟫_ℂ • b m‖ ≤ Real.sqrt δ := by
  have hnorm : ‖b m‖ = 1 := b.orthonormal.norm_eq_one m
  have hre : (⟪u, ⟪b m, u⟫_ℂ • b m⟫_ℂ).re = ‖⟪b m, u⟫_ℂ‖ ^ 2 := by
    rw [inner_smul_right, ← inner_conj_symm (𝕜 := ℂ) u (b m)]
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hsq : ‖u - ⟪b m, u⟫_ℂ • b m‖ ^ 2 ≤ δ := by
    rw [norm_sub_sq (𝕜 := ℂ), hu, norm_smul, hnorm, mul_one]
    change 1 ^ 2 - 2 * (⟪u, ⟪b m, u⟫_ℂ • b m⟫_ℂ).re + ‖⟪b m, u⟫_ℂ‖ ^ 2 ≤ δ
    rw [hre]
    unfold markedReadout at hp
    linarith
  exact (Real.le_sqrt (norm_nonneg _) (le_trans (sq_nonneg _) hsq)).mpr hsq

/-- Distinct successful readouts force the norm of the overlap of their states to be
at most `2√δ`. -/
theorem overlap_norm_le_of_readout (b : OrthonormalBasis ι ℂ V) {m n : ι} (hmn : m ≠ n)
    (u v : V) (δ : ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hpu : 1 - δ ≤ markedReadout b m u) (hpv : 1 - δ ≤ markedReadout b n v) :
    ‖⟪u, v⟫_ℂ‖ ≤ 2 * Real.sqrt δ := by
  classical
  have hbm : ‖b m‖ = 1 := b.orthonormal.norm_eq_one m
  have ho : ⟪b m, b n⟫_ℂ = 0 := by
    simp [orthonormal_iff_ite.mp b.orthonormal, hmn]
  have hother : ‖⟪b m, v⟫_ℂ‖ ≤ Real.sqrt δ := by
    have he : ⟪b m, v - ⟪b n, v⟫_ℂ • b n⟫_ℂ = ⟪b m, v⟫_ℂ := by
      rw [inner_sub_right, inner_smul_right, ho, mul_zero, sub_zero]
    rw [← he]
    exact (norm_inner_le_norm _ _).trans (by simpa [hbm] using residual_le b n v δ hv hpv)
  have hcoeff : ‖⟪b m, u⟫_ℂ‖ ≤ 1 := by
    simpa [hbm, hu] using (norm_inner_le_norm (b m) u)
  have hsplit : ⟪u, v⟫_ℂ =
      ⟪u - ⟪b m, u⟫_ℂ • b m, v⟫_ℂ + ⟪⟪b m, u⟫_ℂ • b m, v⟫_ℂ := by
    rw [← inner_add_left, sub_add_cancel]
  have hleft : ‖⟪u - ⟪b m, u⟫_ℂ • b m, v⟫_ℂ‖ ≤ Real.sqrt δ := by
    exact (norm_inner_le_norm _ _).trans (by simpa [hv] using residual_le b m u δ hu hpu)
  have hright : ‖⟪⟪b m, u⟫_ℂ • b m, v⟫_ℂ‖ ≤ Real.sqrt δ := by
    rw [inner_smul_left, norm_mul, starRingEnd_apply, norm_star]
    calc
      _ ≤ 1 * ‖⟪b m, v⟫_ℂ‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      _ ≤ Real.sqrt δ := by simpa using hother
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

/-- The final overlap functional is at least `(1-4δ)N(N-1)` when every marked basis
outcome has probability at least `1-δ` on its own unit trajectory. -/
theorem overlap_separation_of_readout (b : OrthonormalBasis ι ℂ V)
    (ψ : ι → ℝ → V) (T δ : ℝ) (hδ : 0 ≤ δ) (hnorm : ∀ m, ‖ψ m T‖ = 1)
    (hread : ∀ m, 1 - δ ≤ markedReadout b m (ψ m T)) :
    (1 - 4 * δ) * ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) ≤
      overlapFunctional ψ T := by
  classical
  have hterm (m n : ι) (hmn : m ≠ n) :
      1 - 4 * δ ≤ 1 - ‖⟪ψ m T, ψ n T⟫_ℂ‖ ^ 2 := by
    have h := overlap_norm_le_of_readout b hmn (ψ m T) (ψ n T) δ
      (hnorm m) (hnorm n) (hread m) (hread n)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
    rw [mul_pow, Real.sq_sqrt hδ] at hsq
    linarith
  have hrow (m : ι) : (1 - 4 * δ) * ((Fintype.card ι : ℝ) - 1) ≤
      ∑ n, (1 - ‖⟪ψ m T, ψ n T⟫_ℂ‖ ^ 2) := by
    have hsum := Finset.sum_le_sum (s := Finset.univ.erase m)
      (f := fun _ => 1 - 4 * δ) (g := fun n => 1 - ‖⟪ψ m T, ψ n T⟫_ℂ‖ ^ 2)
      (fun n hn => hterm m n (Ne.symm (Finset.ne_of_mem_erase hn)))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.cast_card_erase_of_mem (Finset.mem_univ m)]
      at hsum
    have hdiag : ‖⟪ψ m T, ψ m T⟫_ℂ‖ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm m]
      norm_num
    have he : (∑ n ∈ Finset.univ.erase m, (1 - ‖⟪ψ m T, ψ n T⟫_ℂ‖ ^ 2)) =
        ∑ n, (1 - ‖⟪ψ m T, ψ n T⟫_ℂ‖ ^ 2) := by
      have h := Finset.sum_erase_add (s := Finset.univ)
        (fun n => 1 - ‖⟪ψ m T, ψ n T⟫_ℂ‖ ^ 2) (Finset.mem_univ m)
      have hzero : 1 - ‖⟪ψ m T, ψ m T⟫_ℂ‖ ^ 2 = 0 := by rw [hdiag]; norm_num
      rw [hzero, add_zero] at h
      exact h
    rw [he] at hsum
    simpa only [Finset.card_univ, mul_comm] using hsum
  have h := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hrow m)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  unfold overlapFunctional
  linarith

/-- The overlap derivative bound depends on the magnitude of the oracle coefficient. This
allows the negative marked projector in the source Hamiltonian. -/
private theorem signed_derivative_le (b : OrthonormalBasis ι ℂ V) (s : ℝ → ℝ)
    (ψ : ι → ℝ → V) (hnorm : ∀ m t, ‖ψ m t‖ = 1)
    (t : ℝ) (hs : |s t| ≤ 1) :
    overlapDeriv b s ψ t ≤ 4 * (Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι) := by
  let a (m n : ι) : ℝ := ‖rankOneAction b (s t) m (ψ n t)‖
  have hcol (n : ι) : (∑ m, a m n) ≤ Real.sqrt (Fintype.card ι) := by
    have he (m : ι) : a m n = ‖rankOneAction b |s t| m (ψ n t)‖ := by
      simp [a, rankOneAction, norm_smul, Real.norm_eq_abs]
    simp only [he]
    exact (sum_rankOneAction_norm_le b |s t| (abs_nonneg _) (ψ n t) (hnorm n t)).trans
      (by simpa using mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (Fintype.card ι)))
  have habs (m n : ι) :
      2 * (⟪ψ m t, rankOneAction b (s t) m (ψ n t) -
        rankOneAction b (s t) n (ψ n t)⟫_ℂ * star ⟪ψ m t, ψ n t⟫_ℂ).im ≤
      2 * (a m n + a n m) :=
    (le_abs_self _).trans (overlap_deriv_abs_le_swap _ _
      (rankOneAction_inner_comm b (s t) m) (rankOneAction_inner_comm b (s t) n)
      _ _ (hnorm m t) (hnorm n t))
  have htotal : (∑ n, ∑ m, a m n) ≤ (Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι) := by
    calc
      _ ≤ ∑ _ : ι, Real.sqrt (Fintype.card ι) := Finset.sum_le_sum (fun n _ => hcol n)
      _ = _ := by simp
  have hswapped := htotal
  rw [Finset.sum_comm] at hswapped
  calc
    overlapDeriv b s ψ t ≤ ∑ m, ∑ n, 2 * (a m n + a n m) :=
      Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => habs m n))
    _ = 2 * (∑ m, ∑ n, a m n) + 2 * (∑ m, ∑ n, a n m) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith

/-- Starting from the same state, the signed rank-one Schrödinger dynamics accumulate
at most `4N√N T` total overlap separation. -/
private theorem signed_overlap_growth_le (b : OrthonormalBasis ι ℂ V)
    (s : ℝ → ℝ) (HD : ℝ → V → V) (hHD : ∀ t x y, ⟪HD t x, y⟫_ℂ = ⟪x, HD t y⟫_ℂ)
    (ψ : ι → ℝ → V) (ψ0 : V)
    (hψ : ∀ m t, HasDerivAt (ψ m)
      ((-Complex.I) • (rankOneAction b (s t) m (ψ m t) + HD t (ψ m t))) t)
    (hnorm : ∀ m t, ‖ψ m t‖ = 1) (hs : ∀ t, |s t| ≤ 1) (hinit : ∀ m, ψ m 0 = ψ0)
    {T : ℝ} (hT : 0 ≤ T) :
    overlapFunctional ψ T ≤ 4 * (Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι) * T := by
  let C := 4 * (Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι)
  have hderiv := overlap_functional_hasDerivAt_sum b s HD hHD ψ hψ
  have hzero : overlapFunctional ψ 0 = 0 := by
    unfold overlapFunctional
    apply Finset.sum_eq_zero
    intro m _
    apply Finset.sum_eq_zero
    intro n _
    rw [hinit n, ← hinit m, inner_self_eq_norm_sq_to_K, hnorm m 0]
    norm_num
  have hlin : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt (fun x => C * x) C (Set.Ici t) t := by
    intro t _
    simpa using ((hasDerivAt_id t).const_mul C).hasDerivWithinAt
  have hc : ContinuousOn (fun x => C * x) (Set.Icc 0 T) := by fun_prop
  exact image_le_of_deriv_right_le_deriv_boundary
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ => (hderiv t).hasDerivWithinAt) (by simp [hzero]) hc hlin
    (fun t _ => signed_derivative_le b s ψ hnorm t (hs t)) ⟨hT, le_rfl⟩

/-- A normalized family of rank-one Schrödinger search trajectories with a common
Hermitian driver, oracle coefficient of magnitude at most one, and per-instance
failure probability `δ` requires time at least `(1-4δ)(N-1)/(4√N)`. The bound is
positive when `δ < 1/4` and there are at least two possible marked items. -/
theorem runtime_lower_bound_of_readout [Nonempty ι]
    (b : OrthonormalBasis ι ℂ V) (s : ℝ → ℝ) (HD : ℝ → V → V)
    (hHD : ∀ t x y, ⟪HD t x, y⟫_ℂ = ⟪x, HD t y⟫_ℂ)
    (ψ : ι → ℝ → V) (ψ0 : V)
    (hψ : ∀ m t, HasDerivAt (ψ m)
      ((-Complex.I) • (rankOneAction b (s t) m (ψ m t) + HD t (ψ m t))) t)
    (hnorm : ∀ m t, ‖ψ m t‖ = 1)
    (hs : ∀ t, |s t| ≤ 1) (hinit : ∀ m, ψ m 0 = ψ0)
    {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hread : ∀ m, 1 - δ ≤ markedReadout b m (ψ m T)) :
    (1 - 4 * δ) * ((Fintype.card ι : ℝ) - 1) / (4 * Real.sqrt (Fintype.card ι)) ≤ T := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hsep := overlap_separation_of_readout b ψ T δ hδ (fun m => hnorm m T) hread
  have hgrowth := signed_overlap_growth_le b s HD hHD ψ ψ0 hψ hnorm hs hinit hT
  apply (div_le_iff₀ (by positivity)).2
  apply (mul_le_mul_iff_of_pos_left hcard).1
  linarith [hsep.trans hgrowth]

end Qatlib.Papers.LocAdiabSrch01.MainResults
