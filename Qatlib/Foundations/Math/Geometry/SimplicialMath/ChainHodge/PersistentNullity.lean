/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Math.Geometry.SimplicialMath.ChainHodge.HarmonicRepresentatives
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

/-!
# Persistent Laplacian nullity for a subcomplex

A simplicial inclusion identifies each earlier chain space with the span of its
simplex basis in the later space. The subspaces below carry those inherited inner
products. The persistent upward boundary is defined on the inverse image of the
earlier middle space under the later boundary. Its range consists of precisely the
earlier chains that are later boundaries. The resulting Laplacian kernel is linearly
equivalent to the actual image of the homology map induced by inclusion.

This is the real chain-space setting of [Hayakawa2021], Theorem 1, and
[McArdleGilyenBerta2022], Appendix A, Equations (21)–(23). The boundary maps are
inputs, with the zero outgoing boundary in degree zero for unreduced homology.
-/

set_option autoImplicit false

namespace Qatlib.Foundations.SimplicialMath.ChainHodge

variable {U V W : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Three consecutive spaces of a real subcomplex, embedded with the inherited inner
products. The two late boundaries preserve the indicated subspaces. -/
structure ChainSegmentSubcomplex (A : V →ₗ[ℝ] W) (B : U →ₗ[ℝ] V) where
  /-- The earlier chain space one degree above the degree of interest. -/
  upper : Submodule ℝ U
  /-- The earlier chain space in the degree of interest. -/
  middle : Submodule ℝ V
  /-- The earlier chain space one degree below the degree of interest. -/
  lower : Submodule ℝ W
  /-- The later outgoing boundary preserves the earlier spaces. -/
  map_down : middle ≤ lower.comap A
  /-- The later incoming boundary preserves the earlier spaces. -/
  map_up : upper ≤ middle.comap B

namespace ChainSegmentSubcomplex

variable {A : V →ₗ[ℝ] W} {B : U →ₗ[ℝ] V}
  (K : ChainSegmentSubcomplex A B)

/-- The outgoing boundary of the earlier complex. -/
def down : K.middle →ₗ[ℝ] K.lower :=
  LinearMap.codRestrict K.lower (A.comp K.middle.subtype) fun x ↦ K.map_down x.property

/-- The incoming boundary of the earlier complex. -/
def up : K.upper →ₗ[ℝ] K.middle :=
  LinearMap.codRestrict K.middle (B.comp K.upper.subtype) fun x ↦ K.map_up x.property

/-- The later chains whose boundary belongs to the earlier middle space. This
subspace inherits the inner product of the later upper chain space. -/
def restrictedDomain : Submodule ℝ U :=
  K.middle.comap B

/-- The later boundary on the restricted domain, taking values in the earlier
middle space. -/
def restrictedUp : K.restrictedDomain →ₗ[ℝ] K.middle :=
  LinearMap.codRestrict K.middle (B.comp K.restrictedDomain.subtype) fun x ↦ x.property

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- A chain in the earlier middle space is in the range of the restricted later
boundary exactly when its inclusion is a later boundary. -/
theorem range_restrictedUp : K.restrictedUp.range = B.range.comap K.middle.subtype := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩
  · rintro ⟨y, hy⟩
    have hy' : B y ∈ K.middle := by
      rw [hy]
      exact x.property
    exact ⟨⟨y, hy'⟩, Subtype.ext hy⟩

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The earlier outgoing boundary kills the image of the restricted later boundary. -/
theorem down_comp_restrictedUp (h : A.comp B = 0) :
    K.down.comp K.restrictedUp = 0 := by
  exact LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun h x.val)

/-- Inclusion of the earlier cycles into the later cycles. -/
def includeCycles : K.down.ker →ₗ[ℝ] A.ker :=
  LinearMap.codRestrict A.ker (K.middle.subtype.comp K.down.ker.subtype) fun x ↦
    congrArg Subtype.val x.property

/-- The inclusion of complexes induces this map on homology quotients. -/
noncomputable def homologyMap :
    (K.down.ker ⧸ cycleBoundaries K.down K.up) →ₗ[ℝ] (A.ker ⧸ cycleBoundaries A B) :=
  (cycleBoundaries K.down K.up).mapQ (cycleBoundaries A B) K.includeCycles (by
    rintro x ⟨y, hy⟩
    exact ⟨y.val, congrArg Subtype.val hy⟩)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- An earlier cycle maps to zero in later homology exactly when it is the boundary
of a later chain in the restricted domain. -/
theorem ker_cycle_to_later_homology :
    ((cycleBoundaries A B).mkQ.comp K.includeCycles).ker =
      cycleBoundaries K.down K.restrictedUp := by
  ext x
  change (cycleBoundaries A B).mkQ (K.includeCycles x) = 0 ↔
    x.val ∈ K.restrictedUp.range
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, K.range_restrictedUp]
  rfl

/-- The persistent Laplacian acts on earlier chains using the adjoint of the
restricted later boundary with the inherited inner products. -/
noncomputable def persistentLaplacian : K.middle →ₗ[ℝ] K.middle :=
  chainLaplacian K.down K.restrictedUp

/-- The image of the inclusion-induced homology map is linearly equivalent to
the kernel of the persistent Laplacian. -/
noncomputable def persistentHomologyEquivHarmonic (h : A.comp B = 0) :
    K.homologyMap.range ≃ₗ[ℝ] K.persistentLaplacian.ker := by
  let f := (cycleBoundaries A B).mkQ.comp K.includeCycles
  have hr : f.range = K.homologyMap.range := by
    rw [homologyMap, Submodule.range_mapQ]
    show LinearMap.range ((cycleBoundaries A B).mkQ.comp K.includeCycles) = _
    rw [LinearMap.range_comp]
  exact (LinearEquiv.ofEq _ _ hr.symm).trans
    (f.quotKerEquivRange.symm.trans
      ((Submodule.quotEquivOfEq _ _ K.ker_cycle_to_later_homology).trans
        (homologyEquivHarmonic K.down K.restrictedUp (K.down_comp_restrictedUp h))))

/-- The persistent Betti number of the subcomplex inclusion equals the nullity of
its persistent Laplacian. -/
theorem finrank_persistentHomology_eq_nullity (h : A.comp B = 0) :
    Module.finrank ℝ K.homologyMap.range = Module.finrank ℝ K.persistentLaplacian.ker :=
  (K.persistentHomologyEquivHarmonic h).finrank_eq

end ChainSegmentSubcomplex
end Qatlib.Foundations.SimplicialMath.ChainHodge
