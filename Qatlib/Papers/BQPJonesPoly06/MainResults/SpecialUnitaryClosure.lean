/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BQPJonesPoly06.MainResults.DecouplingClosure
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix

/-!
# Compact matrix special unitary groups in the decoupling argument

[AharonovArad2011], §6.2, uses compactness of both special unitary
targets. The finite complex matrix model is closed and all matrix entries lie
in the closed unit disk. The coupled closure therefore gives closed normal
subgroups and a continuous quotient isomorphism in the actual matrix groups.
-/

@[expose] public section

namespace Qatlib.Papers.BQPJonesPoly06.MainResults

section

open scoped BigOperators
open Matrix Set

set_option autoImplicit false


/-- Every coordinate of a finite complex unitary matrix lies in the closed
unit disk, because the squared moduli in its row sum to one. -/
theorem unitary_entry_norm_le_one {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (i j : Fin d) : ‖(U : Matrix (Fin d) (Fin d) ℂ) i j‖ ≤ 1 := by
  let A : Matrix (Fin d) (Fin d) ℂ := U.val
  have hh : A * Aᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using U.prop.2
  have coord (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    have h : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) :=
      (Complex.mul_conj' z).trans (Complex.ofReal_pow _ _).symm
    rw [h, Complex.ofReal_re]
  have hsum : (∑ k, ‖A i k‖ ^ 2) = 1 := by
    have hEntry := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i i) hh
    have hRe := congrArg Complex.reCLM hEntry
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, map_sum,
      Complex.reCLM_apply, coord, Complex.one_re] using hRe
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, ← hsum]
  exact Finset.single_le_sum (fun k _ => sq_nonneg ‖A i k‖) (Finset.mem_univ j)

/-- Finite complex determinant-one unitary matrices form a closed subtype. -/
theorem special_unitary_closed (d : ℕ) :
    IsClosed (Matrix.specialUnitaryGroup (Fin d) ℂ :
      Set (Matrix (Fin d) (Fin d) ℂ)) := by
  have hU : IsClosed (Matrix.unitaryGroup (Fin d) ℂ :
      Set (Matrix (Fin d) (Fin d) ℂ)) := isClosed_unitary
  have hDet : Continuous (fun A : Matrix (Fin d) (Fin d) ℂ => A.det) :=
    continuous_id.matrix_det
  exact hU.inter (isClosed_eq hDet continuous_const)

/-- The actual finite complex special unitary matrix group has compact
underlying space, as a closed subset of a product of closed unit disks. -/
theorem compact_special_unitary (d : ℕ) :
    CompactSpace (Matrix.specialUnitaryGroup (Fin d) ℂ) := by
  let ball := Metric.closedBall (0 : ℂ) 1
  let disks : Set (Matrix (Fin d) (Fin d) ℂ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => ball
  have hdisks : IsCompact disks :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsubset : (Matrix.specialUnitaryGroup (Fin d) ℂ :
      Set (Matrix (Fin d) (Fin d) ℂ)) ⊆ disks := by
    intro A hA i _ j _
    have hU : A ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp hA).1
    exact Metric.mem_closedBall.mpr (by
      simpa only [dist_zero_right] using unitary_entry_norm_le_one ⟨A, hU⟩ i j)
  exact isCompact_iff_compactSpace.mp
    (hdisks.of_isClosed_subset (special_unitary_closed d) hsubset)

/-- The group law of the special unitary matrices is continuous in the
usual subtype topology, since inverse is the conjugate transpose. -/
theorem special_unitary_topological_group (d : ℕ) :
    IsTopologicalGroup (Matrix.specialUnitaryGroup (Fin d) ℂ) where
  continuous_inv := continuous_induced_rng.mpr (continuous_subtype_val.star)

end

open Function Set

/-- The coupled closure of the actual finite special unitary representations
supplies closed normal coordinate kernels and a continuous quotient isomorphism.
This is the compactness and quotient part of the decoupling argument. -/
theorem finite_special_unitary_quotients {G : Type*} [Group G] {m n : ℕ}
    (a : G →* Matrix.specialUnitaryGroup (Fin m) ℂ)
    (b : G →* Matrix.specialUnitaryGroup (Fin n) ℂ)
    (ha : DenseRange a) (hb : DenseRange b) :
    let _ := special_unitary_topological_group m
    let _ := special_unitary_topological_group n
    ∃ (L : Subgroup (Matrix.specialUnitaryGroup (Fin m) ℂ))
      (R : Subgroup (Matrix.specialUnitaryGroup (Fin n) ℂ)) (_ : L.Normal) (_ : R.Normal),
      IsClosed (L : Set (Matrix.specialUnitaryGroup (Fin m) ℂ)) ∧
      IsClosed (R : Set (Matrix.specialUnitaryGroup (Fin n) ℂ)) ∧
      (∀ x : Matrix.specialUnitaryGroup (Fin m) ℂ, x ∈ L ↔ (x, 1) ∈ jointClosure a b) ∧
      (∀ y : Matrix.specialUnitaryGroup (Fin n) ℂ, y ∈ R ↔ (1, y) ∈ jointClosure a b) ∧
      ∃ e : (Matrix.specialUnitaryGroup (Fin m) ℂ) ⧸ L ≃*
        (Matrix.specialUnitaryGroup (Fin n) ℂ) ⧸ R, Continuous e := by
  let _ := special_unitary_topological_group m
  let _ := special_unitary_topological_group n
  let _ := compact_special_unitary m
  let _ := compact_special_unitary n
  exact closed_normal_quotients a b ha hb

end Qatlib.Papers.BQPJonesPoly06.MainResults
