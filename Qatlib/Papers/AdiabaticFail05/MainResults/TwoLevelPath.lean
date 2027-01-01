/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.AdiabaticFail05.MainResults.Evolution
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Smooth eigenvectors and the two-level transition coefficient

Appendix A of [FarhiGoldstoneGutmannNagaj2008] gives a smooth orthonormal
eigenbasis on the reduced time interval. Here only the higher eigenvector
needs two continuous derivatives. The coefficient uses the derivative
of this eigenvector, retaining its diagonal phase term. This permits
arbitrary smooth phase choices for both eigenvectors.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults

open Matrix Filter Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Papers.AdiabLimit07.MainResults
open scoped Topology ContDiff

/-- A fixed two-level Hamiltonian with an orthonormal eigenframe and
positive gap on `[0,1]`. All regularity assumptions concern the path and
its eigenvectors independently of the runtime. -/
structure TwoLevelPath where
  /-- The Hamiltonian in reduced time. -/
  ham : ℝ → Matrix Bool Bool ℂ
  /-- Lower energy level. -/
  low : ℝ → ℝ
  /-- Higher energy level. -/
  high : ℝ → ℝ
  /-- The normalized lower eigenvector. -/
  ground : ℝ → QState Bool
  /-- The normalized upper eigenvector. -/
  excited : ℝ → QState Bool
  /-- Self-adjointness on the experiment interval. -/
  hermitian : ∀ s ∈ Set.Icc (0:ℝ) 1, (ham s).IsHermitian
  /-- The two levels do not cross. -/
  positive : ∀ s ∈ Set.Icc (0:ℝ) 1, low s < high s
  /-- Unit norm of the initial band vector at each time. -/
  ground_norm : ∀ s ∈ Set.Icc (0:ℝ) 1, Normalized (ground s)
  /-- Unit norm of the excited band vector at each time. -/
  excited_norm : ∀ s ∈ Set.Icc (0:ℝ) 1, Normalized (excited s)
  /-- Orthogonality of the two eigenspaces. -/
  orthogonal : ∀ s ∈ Set.Icc (0:ℝ) 1, QInner (excited s) (ground s) = 0
  /-- Instantaneous eigenvalue equation of the lower band. -/
  ground_eigen : ∀ s ∈ Set.Icc (0:ℝ) 1, ham s *ᵥ ground s = (low s : ℂ) • ground s
  /-- Instantaneous eigenvalue equation of the upper band. -/
  excited_eigen : ∀ s ∈ Set.Icc (0:ℝ) 1, ham s *ᵥ excited s = (high s : ℂ) • excited s
  /-- A continuous first derivative for the lower eigenvector. -/
  ground_smooth : ∀ s ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ 1 ground s
  /-- Two continuous derivatives for the upper eigenvector. -/
  excited_smooth : ∀ s ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ 2 excited s
  /-- A continuous first derivative for the energy separation. -/
  gap_smooth : ∀ s ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ 1 (fun u => high u - low u) s

namespace TwoLevelPath

variable (P : TwoLevelPath) {s : ℝ}

/-- Completeness follows from the two orthonormal columns in dimension two. -/
theorem resolve (hs : s ∈ Set.Icc (0:ℝ) 1) (w : QState Bool) :
    QInner (P.ground s) w • P.ground s + QInner (P.excited s) w • P.excited s = w := by
  let u := P.ground s
  let v := P.excited s
  let B : Matrix Bool Bool ℂ := Matrix.of fun i j => if j then v i else u i
  have hu : QInner u u = 1 := inner_self_eq_one (P.ground_norm s hs)
  have hv : QInner v v = 1 := inner_self_eq_one (P.excited_norm s hs)
  have h₁ : QInner v u = 0 := P.orthogonal s hs
  have h₂ : QInner u v = 0 := by
    rw [AdiabLimit07.MainResults.inner_conj_symm, h₁, star_zero]
  have hB : Bᴴ * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    cases i <;> cases j
    · exact hu
    · exact h₂
    · exact h₁
    · exact hv
  have hB' : B * Bᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hB)
  have he : outerProduct u + outerProduct v = 1 := by
    rw [← hB']
    ext i j
    simp [outerProduct, B, Matrix.mul_apply, RCLike.star_def, add_comm]
  have hx := congrArg (fun A => A *ᵥ w) he
  simpa only [add_mulVec, one_mulVec, outerProduct_mulVec] using hx

/-- The off-diagonal derivative coefficient divided by the spectral gap. -/
def coupling (s : ℝ) : ℂ :=
  -QInner (deriv P.excited s) (P.ground s) / ((P.high s - P.low s : ℝ) : ℂ)

/-- The diagonal derivative coefficient accounts for a time-dependent phase. -/
def phaseRate (s : ℝ) : ℂ := QInner (deriv P.excited s) (P.excited s)

private theorem inner_smooth {u v : ℝ → QState Bool} (hu : ContDiffAt ℝ 1 u s)
    (hv : ContDiffAt ℝ 1 v s) : ContDiffAt ℝ 1 (fun t => QInner (u t) (v t)) s := by
  have h (i : Bool) : ContDiffAt ℝ 1 (fun t => star (u t i) * v t i) s :=
    (Complex.conjCLE.contDiff.contDiffAt.comp s (contDiffAt_pi.mp hu i)).mul
      (contDiffAt_pi.mp hv i)
  exact ContDiffAt.sum (s := Finset.univ) fun i _ => h i

/-- The coefficient is continuously differentiable on the path, since the
denominator is positive and the upper eigenvector is twice differentiable. -/
theorem coupling_smooth (hs : s ∈ Set.Icc (0:ℝ) 1) : ContDiffAt ℝ 1 P.coupling s := by
  have hn := inner_smooth ((P.excited_smooth s hs).derivWithin (m := 1) (by norm_num))
    (P.ground_smooth s hs)
  have hd : ContDiffAt ℝ 1 (fun t => ((P.high t - P.low t : ℝ) : ℂ)) s :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp s (P.gap_smooth s hs)
  unfold coupling
  simp_rw [div_eq_mul_inv]
  exact hn.neg.mul (hd.inv (Complex.ofReal_ne_zero.mpr (sub_pos.mpr (P.positive s hs)).ne'))

/-- The phase coefficient is purely imaginary on the open interval,
by differentiating normalization. -/
theorem phaseRate_re (hs : s ∈ Set.Ioo (0:ℝ) 1) : (P.phaseRate s).re = 0 := by
  have hd := ((P.excited_smooth s (Set.Ioo_subset_Icc_self hs)).differentiableAt
    (by norm_num)).hasDerivAt
  have he : (fun t => QInner (P.excited t) (P.excited t)) =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact inner_self_eq_one (P.excited_norm t (Set.Ioo_subset_Icc_self ht))
  have h := ((overlap_derivative hd hd).congr_of_eventuallyEq he.symm).unique
    (hasDerivAt_const s (1:ℂ))
  rw [AdiabLimit07.MainResults.inner_conj_symm (P.excited s) (deriv P.excited s)] at h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, RCLike.star_def, Complex.conj_re, Complex.zero_re] at hr
  unfold phaseRate
  linarith

/-- On the open interval this is exactly the off-diagonal coefficient
`⟨φ₁, dφ₀/ds⟩ / g` from Appendix A. -/
theorem coupling_eq (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    P.coupling s = QInner (P.excited s) (deriv P.ground s) /
      ((P.high s - P.low s : ℝ) : ℂ) := by
  have hv := ((P.excited_smooth s (Set.Ioo_subset_Icc_self hs)).differentiableAt
    (by norm_num)).hasDerivAt
  have hu := ((P.ground_smooth s (Set.Ioo_subset_Icc_self hs)).differentiableAt
    (by norm_num)).hasDerivAt
  have he : (fun t => QInner (P.excited t) (P.ground t)) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact P.orthogonal t (Set.Ioo_subset_Icc_self ht)
  have h := ((overlap_derivative hv hu).congr_of_eventuallyEq he.symm).unique
    (hasDerivAt_const s (0:ℂ))
  rw [coupling, neg_eq_of_add_eq_zero_right h]

/-- A continuous bound on the inhomogeneous part of the corrected
amplitude equation. Its ingredients depend only on the fixed path. -/
def remainderBound (s : ℝ) : ℝ :=
  ‖deriv P.coupling s‖ + ‖P.coupling s‖ *
    (Real.sqrt (nrmSq (deriv P.ground s)) + ‖P.phaseRate s‖)

/-- A single constant bounds the correction for the whole interval,
independently of the runtime and the evolved vector. -/
theorem bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0:ℝ) 1, P.remainderBound s ≤ C := by
  have hc : ContinuousOn P.remainderBound (Set.Icc 0 1) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have h₁ := P.coupling_smooth hx
    have h₂ := (h₁.derivWithin (m := 0) (by norm_num)).continuousAt
    have h₃ := ((P.ground_smooth x hx).derivWithin (m := 0) (by norm_num)).continuousAt
    have h₄ : ContinuousAt P.phaseRate x :=
      (inner_smooth ((P.excited_smooth x hx).derivWithin (m := 1) (by norm_num))
        ((P.excited_smooth x hx).of_le (by norm_num))).continuousAt
    exact h₂.norm.add (h₁.continuousAt.norm.mul
      ((nrmSq_continuous.continuousAt.comp h₃).sqrt.add h₄.norm))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max C 0, le_max_right _ _, fun x hx =>
    (le_abs_self _).trans ((hC x hx).trans (le_max_left _ _))⟩

end TwoLevelPath

end Qatlib.Papers.AdiabaticFail05.MainResults
