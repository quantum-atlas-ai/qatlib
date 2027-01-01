/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.AdiabLimit07.MainResults.HadamardDriver
public import Qatlib.Concepts.Dynamics.Evolution.TimeEvolution.TimeOrderedEvolution
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The continuous-time evolution in the adiabatic lower bounds

For both Hamiltonian families of [FarhiGoldstoneGutmannNagaj2008]
we use the ordinary Schrödinger equation on the open time interval,
with continuity at its endpoints. The ordered exponential supplies
the unique trajectory for continuous Hamiltonians. The comparison
arguments also apply directly to any such classical solution.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabLimit07.MainResults
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A classical solution of `i ψ̇ = H ψ` on the experiment interval.
The time parameter in Appendix A is the rescaled time, with `T H` as
the corresponding Hamiltonian. -/
structure Evolves (H : ℝ → Matrix ι ι ℂ) (ψ : ℝ → QState ι) (T : ℝ) : Prop where
  continuous : ContinuousOn ψ (Set.Icc 0 T)
  equation : ∀ t ∈ Set.Ioo 0 T, HasDerivAt ψ ((-Complex.I) • (H t *ᵥ ψ t)) t

/-- Evolution from a given vector using the library's time-ordered propagator. -/
def evolve (H : ℝ → Matrix ι ι ℂ) (v : QState ι) (t : ℝ) : QState ι :=
  orderedEvolution (fun s => Complex.I • H s) 0 t *ᵥ v

variable {G H : ℝ → Matrix ι ι ℂ} {φ ψ : ℝ → QState ι} {T t : ℝ}

/-- The propagated state at the start of the experiment. -/
@[simp] theorem evolve_zero (H : ℝ → Matrix ι ι ℂ) (v : QState ι) : evolve H v 0 = v := by
  simp [evolve]

/-- Continuous drivers produce actual trajectories for every duration. -/
theorem evolve_solves (hH : Continuous H) (v : QState ι) (T : ℝ) : Evolves H (evolve H v) T := by
  let A := fun s => Complex.I • H s
  let S := orderedEvolution A 0
  have ha : Continuous A := hH.const_smul Complex.I
  have hd (u : ℝ) : HasDerivAt (evolve H v) ((-Complex.I) • (H u *ᵥ evolve H v u)) u := by
    have hm : HasDerivAt S (-(A u * S u)) u := orderedEvolution_hasDerivAt A ha 0 u
    apply hasDerivAt_pi.mpr
    intro i
    have hx : HasDerivAt (fun s => (S s *ᵥ v) i) (((-(A u * S u)) *ᵥ v) i) u := by
      exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hm i) j).mul_const (v j)
    rw [neg_mulVec, ← mulVec_mulVec, show A u = Complex.I • H u from rfl,
      smul_mulVec, ← neg_smul] at hx
    exact hx
  exact ⟨(continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt).continuousOn,
    fun u _ => hd u⟩

omit [DecidableEq ι] in
/-- Product rule in the library's finite complex coordinates. -/
theorem overlap_derivative {u v : QState ι} (hφ : HasDerivAt φ u t) (hψ : HasDerivAt ψ v t) :
    HasDerivAt (fun s => QInner (φ s) (ψ s)) (QInner u (ψ t) + QInner (φ t) v) t := by
  simpa only [QInner, Qatlib.Foundations.PureStateMath.Inner, dotProduct, Pi.star_apply,
    Pi.mul_apply, Finset.sum_add_distrib] using!
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.mp hφ i).star.mul (hasDerivAt_pi.mp hψ i))

/-- The common driver cancels from the derivative of an overlap. -/
theorem Evolves.overlap (hφ : Evolves G φ T) (hψ : Evolves H ψ T)
    (ht : t ∈ Set.Ioo 0 T) (hG : (G t).IsHermitian) :
    HasDerivAt (fun s => QInner (φ s) (ψ s))
      (Complex.I * QInner (φ t) ((G t - H t) *ᵥ ψ t)) t := by
  have hd := overlap_derivative (hφ.equation t ht) (hψ.equation t ht)
  have h := inner_mulVec_left_rect (G t) (φ t) (ψ t)
  rw [hG.eq] at h
  change QInner (G t *ᵥ φ t) (ψ t) = QInner (φ t) (G t *ᵥ ψ t) at h
  rw [AdiabLimit07.MainResults.inner_smul_left, h, AdiabLimit07.MainResults.inner_smul_right, star_neg, RCLike.star_def, Complex.conj_I,
    neg_neg] at hd
  rw [sub_mulVec, AdiabLimit07.MainResults.inner_sub_right, mul_sub, sub_eq_add_neg, ← neg_mul]
  exact hd

omit [DecidableEq ι] in
/-- Squared Euclidean length varies continuously with finite coordinates. -/
theorem nrmSq_continuous : Continuous (nrmSq (I := ι)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private theorem real_part {f : ℝ → ℂ} {y : ℂ} (hf : HasDerivAt f y t) :
    HasDerivAt (fun s => (f s).re) y.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

private theorem Evolves.nrmSq_deriv (hψ : Evolves H ψ T) (ht : t ∈ Set.Ioo 0 T)
    (hH : (H t).IsHermitian) : HasDerivAt (fun s => nrmSq (ψ s)) 0 t := by
  have h := real_part (hψ.overlap hψ ht hH)
  simp only [inner_self_nrmSq, Complex.ofReal_re] at h
  simpa [QInner, Qatlib.Foundations.PureStateMath.Inner] using h

/-- Hermitian dynamics preserves squared Euclidean length. This applies
to differences of two solutions, including vectors of length zero. -/
theorem Evolves.preserved (hψ : Evolves H ψ T)
    (hH : ∀ u ∈ Set.Ioo 0 T, (H u).IsHermitian) (ht : t ∈ Set.Icc 0 T) :
    nrmSq (ψ t) = nrmSq (ψ 0) := by
  rcases ht.1.eq_or_lt with he | hp
  · rw [he]
  have hd (u : ℝ) (hu : u ∈ Set.Ioo 0 t) : HasDerivAt (fun s => nrmSq (ψ s)) 0 u := by
    have hu' : u ∈ Set.Ioo 0 T := ⟨hu.1, hu.2.trans_le ht.2⟩
    exact hψ.nrmSq_deriv hu' (hH u hu')
  have hc : ContinuousOn (fun s => nrmSq (ψ s)) (Set.Icc 0 t) :=
    nrmSq_continuous.comp_continuousOn (hψ.continuous.mono (Set.Icc_subset_Icc_right ht.2))
  obtain ⟨u, _, hu⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hp hc hd
  rw [sub_zero, eq_div_iff hp.ne', zero_mul] at hu
  exact sub_eq_zero.mp hu.symm

/-- A normalized input stays normalized throughout a Hermitian evolution. -/
theorem Evolves.normalized (hψ : Evolves H ψ T)
    (hH : ∀ u ∈ Set.Ioo 0 T, (H u).IsHermitian) (h₀ : Normalized (ψ 0))
    (ht : t ∈ Set.Icc 0 T) : Normalized (ψ t) :=
  (hψ.preserved hH ht).trans h₀

/-- Uniqueness on the experiment interval, with continuity of the
Hamiltonian needed only when constructing the ordered exponential. -/
theorem Evolves.unique (hφ : Evolves H φ T) (hψ : Evolves H ψ T)
    (hH : ∀ u ∈ Set.Ioo 0 T, (H u).IsHermitian) (h₀ : φ 0 = ψ 0)
    (ht : t ∈ Set.Icc 0 T) : φ t = ψ t := by
  have hd : Evolves H (fun u => φ u - ψ u) T := by
    refine ⟨hφ.continuous.sub hψ.continuous, fun u hu => ?_⟩
    rw [mulVec_sub, smul_sub]
    exact (hφ.equation u hu).sub (hψ.equation u hu)
  have hnorm : nrmSq (φ t - ψ t) = 0 := by
    simpa [h₀, nrmSq] using hd.preserved hH ht
  funext i
  have hz := Finset.single_le_sum (f := fun j => ‖(φ t - ψ t) j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have he := le_antisymm (hz.trans_eq hnorm) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

omit [DecidableEq ι] in
private theorem distance_eq (u v : QState ι) :
    nrmSq (u - v) = nrmSq u + nrmSq v - 2 * (QInner u v).re := by
  have he := congrArg Complex.re (inner_self_nrmSq (u - v))
  rw [AdiabLimit07.MainResults.inner_sub_left, AdiabLimit07.MainResults.inner_sub_right,
    AdiabLimit07.MainResults.inner_sub_right, inner_self_nrmSq, inner_self_nrmSq,
    AdiabLimit07.MainResults.inner_conj_symm v u] at he
  simp only [Complex.sub_re, Complex.ofReal_re, RCLike.star_def, Complex.conj_re] at he
  linarith only [he]

/-- Exact derivative of the squared Euclidean distance, before taking
absolute values in Lemma 1. The sign uses the convention `i ψ̇ = H ψ`. -/
theorem Evolves.distance_derivative (hφ : Evolves G φ T) (hψ : Evolves H ψ T)
    (ht : t ∈ Set.Ioo 0 T) (hG : (G t).IsHermitian) (hH : (H t).IsHermitian) :
    HasDerivAt (fun s => nrmSq (φ s - ψ s))
      (2 * (QInner (φ t) ((G t - H t) *ᵥ ψ t)).im) t := by
  have hd := ((hφ.nrmSq_deriv ht hG).add (hψ.nrmSq_deriv ht hH)).sub
    ((real_part (hφ.overlap hψ ht hG)).const_mul 2)
  simp_rw [distance_eq]
  simpa [Complex.mul_re] using! hd

end Qatlib.Papers.AdiabaticFail05.MainResults
