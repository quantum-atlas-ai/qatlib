/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.Kets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact walk amplitudes under relabeling of a graph

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

/-- Equivariance of the matrix exponential under a simultaneous
relabeling of its two indices. -/
theorem reindex_evolution (H : Matrix ι ι ℂ) (e : Equiv.Perm ι) (t : ℝ) :
    HamiltonianEvolution (reindex e e H) t = reindex e e (HamiltonianEvolution H t) := by
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  have he : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  have hr : ∀ A, reindex e e A = φ A := fun _ => rfl
  rw [hr,hr,HamiltonianEvolution,HamiltonianEvolution,← map_smul φ]
  symm
  apply NormedSpace.map_exp_of_mem_ball (𝕂:=ℂ) φ he
  rw [NormedSpace.expSeries_radius_eq_top]
  exact edist_lt_top _ _

/-- The amplitude at the relabeled vertex starting from a permutation
invariant input equals the original amplitude. -/
theorem reindex_walk (H : Matrix ι ι ℂ) (e : Equiv.Perm ι) (t : ℝ) (i : ι)
    (hu : ∀ j, u (e j) = u j) :
    walk (reindex e e H) t u (e i) = walk H t u i := by
  have he : u.ofLp ∘ e = u.ofLp := funext hu
  rw [walk,walk,at_vertex,at_vertex,reindex_evolution,reindex_apply,
    Matrix.submatrix_mulVec_equiv,Equiv.symm_symm,he,Function.comp_apply,Equiv.symm_apply_apply]

omit [Fintype ι] in
/-- The rank-one marking projection transforms with its vertex. -/
theorem reindex_mark (e : Equiv.Perm ι) (i : ι) :
    reindex e e (mark i) = mark (e i) := by
  ext u v
  simp only [reindex_apply,submatrix_apply,mark,diagonal_apply,EmbeddingLike.apply_eq_iff_eq,
    Equiv.symm_apply_eq]

/-- The only required symmetry of the driver is entrywise equivariance. -/
theorem marked_equiv (H : Matrix ι ι ℂ) (e : Equiv.Perm ι) (t : ℝ) (i : ι)
    (hh : ∀ x y, H (e x) (e y) = H x y) (hu : ∀ j, u (e j) = u j) :
    walk (H - mark (e i)) t u (e i) = walk (H - mark i) t u i := by
  have hd : reindex e e H = H := by
    ext x y
    simpa [reindex_apply] using (hh (e.symm x) (e.symm y)).symm
  have hm : reindex e e (H-mark i) = H-mark (e i) := by
    have he : reindex e e (H-mark i) = reindex e e H - reindex e e (mark i) := rfl
    rw [he,hd,reindex_mark]
  rw [← hm]
  exact reindex_walk _ _ _ _ hu

end Qatlib.Papers.Connectivity14.MainResults.Physical
