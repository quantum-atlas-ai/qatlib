/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.AdiabaticFail05.MainResults.Evolution
public import Qatlib.Papers.AdiabaticFail05.MainResults.PermutationFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The ordered permutation-distance bound

Lemma 1 of [FarhiGoldstoneGutmannNagaj2008] sums squared distances
over all starting permutations and all swaps between zero and an
excited label. The expression keeps a zero self-distance at label
zero. Each unordered edge is counted in both directions, as in the
derivative calculation on page 8.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabLimit07.MainResults

variable {N : ℕ} [NeZero N] {T : ℝ}

/-- Hamiltonian (14) with a permutation-independent driver and real schedule. -/
def scrambledHamiltonian (D : ℝ → Matrix (Fin N) (Fin N) ℂ) (c : ℝ → ℝ)
    (h : Fin N → ℝ) (π : Equiv.Perm (Fin N)) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  D t + (c t : ℂ) • scrambledCost h π

/-- Sum of squared coordinate distances over the ordered transposition pairs. -/
def orderedDistance (ψ : Equiv.Perm (Fin N) → QState (Fin N)) : ℝ :=
  ∑ π, ∑ a : Fin N, nrmSq (ψ π - ψ (π * Equiv.swap 0 a))

private theorem trivial_swap (π : Equiv.Perm (Fin N)) : π * Equiv.swap 0 0 = π := by
  rw [Equiv.swap_self]
  exact mul_one π

/-- The self-distance for the trivial swap vanishes, leaving `N!(N-1)`
ordered summands. -/
theorem orderedDistance_nontrivial (ψ : Equiv.Perm (Fin N) → QState (Fin N)) :
    orderedDistance ψ = ∑ π, ∑ a ∈ Finset.univ.erase (0 : Fin N),
      nrmSq (ψ π - ψ (π * Equiv.swap 0 a)) := by
  refine Finset.sum_congr rfl fun π _ => ?_
  exact (Finset.sum_erase (s := Finset.univ) (a := (0 : Fin N)) (f := fun a => nrmSq
    (ψ π - ψ (π * Equiv.swap 0 a))) (by rw [trivial_swap]; simp [nrmSq])).symm

omit [NeZero N] in
/-- Each computational amplitude of a normalized state has norm at most one. -/
theorem coordinate_norm_le_one {ι : Type} [Fintype ι] {v : QState ι}
    (hv : Normalized v) (i : ι) : ‖v i‖ ≤ 1 := by
  have h : ‖v i‖^2 ≤ 1 := (Finset.single_le_sum (f := fun j => ‖v j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hv
  nlinarith

variable {D : ℝ → Matrix (Fin N) (Fin N) ℂ} {c : ℝ → ℝ} {h : Fin N → ℝ}
  {ψ : Equiv.Perm (Fin N) → ℝ → QState (Fin N)} {v : QState (Fin N)}

omit [NeZero N] in
/-- Every scrambled Hamiltonian at a Hermitian driver value is Hermitian. -/
theorem scrambled_hermitian {t : ℝ} (hD : (D t).IsHermitian) (c : ℝ → ℝ)
    (h : Fin N → ℝ) (π : Equiv.Perm (Fin N)) :
    (scrambledHamiltonian D c h π t).IsHermitian := by
  have hp : (scrambledCost h π)ᴴ = scrambledCost h π := by simp [scrambledCost]
  simp only [scrambledHamiltonian, Matrix.IsHermitian, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, hD.eq, hp, Complex.star_def, Complex.conj_ofReal]

private theorem swap_action (h₀ : h 0 = 0) (π : Equiv.Perm (Fin N))
    (a : Fin N) (u : QState (Fin N)) :
    (scrambledCost h π - scrambledCost h (π * Equiv.swap 0 a)) *ᵥ u =
      (h a : ℂ) • (u (π a) • Ket (π a) - u (π 0) • Ket (π 0)) := by
  by_cases ha : a = 0
  · subst a
    rw [trivial_swap]
    simp [h₀]
  have hp : π a ≠ π 0 := π.injective.ne ha
  change (scrambledCost h π - scrambledCost h ((Equiv.swap 0 a).trans π)) *ᵥ u = _
  rw [scrambled_cost_swap h h₀]
  funext z
  rw [Matrix.mulVec_diagonal]
  by_cases hy : z = π a
  · simp [Qatlib.Foundations.PureStateMath.Ket, hy, hp]
  by_cases hx : z = π 0
  · simp [Qatlib.Foundations.PureStateMath.Ket, hx, hp.symm]
  simp [Qatlib.Foundations.PureStateMath.Ket, hy, hx]

omit [NeZero N] in
private theorem inner_ket (u : QState (Fin N)) (i : Fin N) : QInner u (Ket i) = star (u i) := by
  simp [QInner, Qatlib.Foundations.PureStateMath.Inner, Qatlib.Foundations.PureStateMath.Ket, dotProduct]

private theorem distance_rate {t : ℝ} (h₀ : h 0 = 0) (hpos : ∀ a, 0 ≤ h a)
    (hc : |c t| ≤ 1) (π : Equiv.Perm (Fin N)) (a : Fin N)
    {u w : QState (Fin N)} (hu : Normalized u) (hw : Normalized w) :
    let π' := π * Equiv.swap 0 a
    2 * (QInner u ((scrambledHamiltonian D c h π t -
      scrambledHamiltonian D c h π' t) *ᵥ w)).im ≤
      2 * (h a * (‖u (π a)‖ + ‖w (π' a)‖)) := by
  intro π'
  have hpa : π' a = π 0 := by simp [π']
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (Complex.im_le_norm _).trans
  unfold scrambledHamiltonian
  rw [hpa, add_sub_add_left_eq_sub, ← smul_sub, smul_mulVec]
  unfold π'
  rw [swap_action h₀, AdiabLimit07.MainResults.inner_smul_right,
    AdiabLimit07.MainResults.inner_smul_right, AdiabLimit07.MainResults.inner_sub_right,
    AdiabLimit07.MainResults.inner_smul_right, AdiabLimit07.MainResults.inner_smul_right,
    inner_ket, inner_ket, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (norm_nonneg _) hc).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos a)]
  apply mul_le_mul_of_nonneg_left _ (hpos a)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_star, norm_star]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (coordinate_norm_le_one hw _))
    (mul_le_of_le_one_right (norm_nonneg _) (coordinate_norm_le_one hu _))

/-- The root-mean-square cost of Eq. (15). The zero-cost label contributes
zero in the numerator, with the denominator counting the other labels. -/
def rmsCost (h : Fin N → ℝ) : ℝ := Real.sqrt ((∑ i, h i ^ 2) / (N - 1 : ℝ))

/-- Lemma 1 for solutions of the actual Schrödinger equations with the
same normalized input and arbitrary common driver. The factorial comes
from summing the amplitude bound over every permutation. -/
theorem lemma1_evolution (hN : 1 < N) (hT : 0 ≤ T)
    (h₀ : h 0 = 0) (hpos : ∀ a, 0 ≤ h a)
    (hD : ∀ t ∈ Set.Ioo 0 T, (D t).IsHermitian)
    (hc : ∀ t ∈ Set.Ioo 0 T, |c t| ≤ 1)
    (hv : Normalized v) (hinit : ∀ π, ψ π 0 = v)
    (hψ : ∀ π, Evolves (scrambledHamiltonian D c h π) (ψ π) T) :
    orderedDistance (fun π => ψ π T) ≤
      4 * rmsCost h * T * N.factorial * Real.sqrt (N - 1 : ℝ) := by
  let F := fun t => orderedDistance (fun π => ψ π t)
  let K := 4 * rmsCost h * N.factorial * Real.sqrt (N - 1 : ℝ)
  have hcont : ContinuousOn F (Set.Icc 0 T) := by
    refine continuousOn_finsetSum _ (fun π _ => continuousOn_finsetSum _ fun a _ => ?_)
    exact nrmSq_continuous.comp_continuousOn
      ((hψ π).continuous.sub (hψ (π * Equiv.swap 0 a)).continuous)
  have hd (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
      DifferentiableAt ℝ F t ∧ deriv F t ≤ K := by
    have hh (π) := scrambled_hermitian (hD t ht) c h π
    have hn (π) : Normalized (ψ π t) :=
      (hψ π).normalized (fun u hu => scrambled_hermitian (hD u hu) c h π)
        (by rw [hinit]; exact hv) (Set.Ioo_subset_Icc_self ht)
    let d := fun π a =>
      let π' := π * Equiv.swap 0 a
      2 * (QInner (ψ π t) ((scrambledHamiltonian D c h π t -
        scrambledHamiltonian D c h π' t) *ᵥ ψ π' t)).im
    have hder : HasDerivAt F (∑ π, ∑ a, d π a) t := by
      exact HasDerivAt.fun_sum (u := Finset.univ) fun π _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
          (hψ π).distance_derivative (hψ (π * Equiv.swap 0 a)) ht (hh π) (hh _)
    refine ⟨hder.differentiableAt, hder.deriv.le.trans ?_⟩
    apply le_trans _ (permutation_flux_rms hN h (fun π => ψ π t) hn)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun π _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => distance_rate h₀ hpos (hc t ht) π a (hn π) (hn _)
  have hi : F 0 = 0 := by simp [F, orderedDistance, hinit, nrmSq]
  have hb := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 T) hcont
    (fun t ht => (hd t (by simpa only [interior_Icc] using ht)).1.differentiableWithinAt)
    (C := K) (fun t ht => (hd t (by simpa only [interior_Icc] using ht)).2)
    0 (Set.left_mem_Icc.mpr hT) T (Set.right_mem_Icc.mpr hT) hT
  rw [hi, sub_zero, sub_zero] at hb
  exact hb.trans_eq (by unfold K; ring)

omit [NeZero N] in
open scoped Matrix.Norms.L2Operator in
/-- For continuous driver and schedule the ordered propagator supplies
the trajectory used in Lemma 1, independently for every permutation. -/
theorem scrambled_evolve_solves (hD : Continuous D) (hc : Continuous c)
    (h : Fin N → ℝ) (v : QState (Fin N)) (T : ℝ) (π : Equiv.Perm (Fin N)) :
    Evolves (scrambledHamiltonian D c h π)
      (evolve (scrambledHamiltonian D c h π) v) T :=
  evolve_solves (hD.add ((Complex.continuous_ofReal.comp hc).smul continuous_const)) v T

/-- A strictly positive cost away from zero makes the RMS denominator
in Theorem 2 nonzero. -/
theorem rmsCost_pos (hN : 1 < N) (hh : ∀ a, a ≠ 0 → 0 < h a) : 0 < rmsCost h := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  let a : Fin N := ⟨1, hN⟩
  have ha : a ≠ 0 := by intro he; exact Nat.one_ne_zero (congrArg Fin.val he)
  apply Real.sqrt_pos.mpr
  apply div_pos _ (sub_pos.mpr hn)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨a, Finset.mem_univ _, pow_pos (hh a ha) 2⟩

end Qatlib.Papers.AdiabaticFail05.MainResults
