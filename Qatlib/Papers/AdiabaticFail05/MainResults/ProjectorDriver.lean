/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.AdiabaticFail05.MainResults.Evolution
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The uniform-state penalty and the ground projector

Theorem 1 of [FarhiGoldstoneGutmannNagaj2008] uses a diagonal cost
Hamiltonian and the penalty `E (I - |s⟩⟨s|)` from Eq. (8). Here the
unscaled penalty has rank `N-1`. The ground space of the diagonal cost
can be degenerate. Its dimension and Born probability are computed from
the set of minimizing labels.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Papers.AdiabLimit07.MainResults
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

/-- All labels attaining the least value of the cost function. -/
def minima (h : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => ∀ j, h i ≤ h j)

/-- The orthogonal projector onto the span of the indicated basis labels. -/
def labelProjector (S : Finset (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal fun i => if i ∈ S then 1 else 0

/-- The rank, orthogonality and measurement interpretation of a label
projector. These identities hold for an arbitrary subset and vector. -/
theorem labelProjector_spec (S : Finset (Fin N)) (v : QState (Fin N)) :
    let P := labelProjector S
    P.IsHermitian ∧ P * P = P ∧ P.rank = S.card ∧
      QInner v (P *ᵥ v) = (MeasureProb v S : ℂ) := by
  intro P
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold P labelProjector
    rw [isHermitian_diagonal_iff]
    intro i
    split <;> simp [IsSelfAdjoint]
  · unfold P labelProjector
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  · classical
    unfold P labelProjector
    rw [Matrix.rank_diagonal]
    simp
  · unfold P labelProjector MeasureProb BornProb
    rw [QInner, inner_apply, Complex.ofReal_sum]
    have he : S = Finset.univ.filter (fun i => i ∈ S) := by simp
    conv_rhs => rw [he, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, ite_eq_left hi, one_mul, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
    simp [hi]

/-- For a minimizing label `j`, the vectors fixed by the indicated projector
are precisely those in the eigenspace at the energy `h j`. -/
theorem minima_fixed_iff {h : Fin N → ℝ} {j : Fin N} (hj : j ∈ minima h)
    (v : QState (Fin N)) :
    labelProjector (minima h) *ᵥ v = v ↔
      diagonal (fun i => (h i : ℂ)) *ᵥ v = (h j : ℂ) • v := by
  have hmin := (Finset.mem_filter.mp hj).2
  have he (i) : i ∈ minima h ↔ h i = h j := by
    refine ⟨fun hi => le_antisymm ((Finset.mem_filter.mp hi).2 j) (hmin i), fun hi => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi]; exact hmin⟩
  rw [funext_iff, funext_iff]
  refine forall_congr' fun i => ?_
  rw [labelProjector, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
    Pi.smul_apply, smul_eq_mul]
  simp only [he]
  by_cases h' : h i = h j
  · simp [h']
  rw [ite_eq_right h', zero_mul]
  simp [Ne.symm h', mul_eq_mul_right_iff, eq_comm]

/-- The dimensionless part of Eq. (8). -/
def uniformPenalty (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  1 - outerProduct (Uniform (Fin N))

/-- The actual linear interpolation of Theorem 1. -/
def projectorPath (h : Fin N → ℝ) (E T t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((E * (1 - t/T) : ℝ) : ℂ) • uniformPenalty N +
    ((t/T : ℝ) : ℂ) • diagonal (fun i => (h i : ℂ))

variable [NeZero N]

/-- The driver of Eq. (8) penalizes the orthogonal complement of one vector.
Its rank is `N-1` before multiplication by the positive energy scale. -/
theorem uniformPenalty_rank (N : ℕ) [NeZero N] : (uniformPenalty N).rank = N-1 := by
  let v := Uniform (Fin N)
  let A := uniformPenalty N
  have hn : Normalized v := normalized_uniform Fintype.card_pos
  have hv : v ≠ 0 := by
    intro h
    have he := inner_self_eq_one hn
    rw [h] at he
    simp [Qatlib.Foundations.PureStateMath.Inner] at he
  have hker : A.mulVecLin.ker = Submodule.span ℂ ({v} : Set (QState (Fin N))) := by
    ext w
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    change (1 - outerProduct v) *ᵥ w = 0 ↔ ∃ c : ℂ, c • v = w
    rw [sub_mulVec, one_mulVec, outerProduct_mulVec, sub_eq_zero]
    refine ⟨fun h => ⟨_, h.symm⟩, ?_⟩
    rintro ⟨c, rfl⟩
    rw [show Qatlib.Foundations.PureStateMath.Inner v (c • v) = c * QInner v v from
      AdiabLimit07.MainResults.inner_smul_right v v c, show QInner v v = 1 from inner_self_eq_one hn,
      mul_one]
  have hdim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [hker, finrank_span_singleton hv, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  change Module.finrank ℂ A.mulVecLin.range = N-1
  omega

/-- Hermiticity of the interpolated Hamiltonian at every real parameter. -/
theorem projectorPath_hermitian (h : Fin N → ℝ) (E T t : ℝ) :
    (projectorPath h E T t).IsHermitian := by
  have hp : (outerProduct (Uniform (Fin N))).IsHermitian :=
    (isOrthogonalProjector_outerProduct (normalized_uniform Fintype.card_pos)).2
  have hd : (diagonal (fun i => (h i : ℂ))).IsHermitian :=
    isHermitian_diagonal_iff.mpr fun _ => by simp [IsSelfAdjoint, RCLike.star_def]
  exact ((isHermitian_one.sub hp).smul (by simp [IsSelfAdjoint, RCLike.star_def])).add
    (hd.smul (by simp [IsSelfAdjoint, RCLike.star_def]))

omit [NeZero N] in
/-- The linear interpolation admits a trajectory for every experiment duration. -/
theorem projectorPath_continuous (h : Fin N → ℝ) (E T : ℝ) :
    Continuous (projectorPath h E T) := by
  unfold projectorPath
  fun_prop

end Qatlib.Papers.AdiabaticFail05.MainResults
