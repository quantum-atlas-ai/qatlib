/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Networks.MpsAdaptation.MpsTransfer.TensorNetwork
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev

/-!
# Boundary Hilbert space of a finite tensor network

The coefficients of the output are the finite graph contractions in the computational basis.
A `Qatlib.Concepts.MpsAdaptation.MpsTransfer.TensorNet` carries the pairing and dimension
of every half-edge. Its `Qatlib.Concepts.MpsAdaptation.MpsTransfer.netBondDimension`
is the maximum internal dimension, with value zero when there are no internal edges.
A boundary layout orders the open legs, preserving each leg's dimension. The Euclidean norm
is invariant under a change of layout and is controlled by the local Euclidean norms and the
number of internal assignments. Paired ports on the same vertex use the same summation index,
as do paired ports on different vertices.
-/

@[expose] public noncomputable section

namespace Qatlib.Concepts.TensorNetwork.TensorNetDefs

open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.TensorNetwork.GaugeInvariance
open scoped BigOperators

/-- A choice of order for the open legs of a finite tensor network. -/
structure BoundaryLayout (N : TensorNet) (k : ℕ) where
  legs : Fin k ≃ OpenLeg N

/-- Configurations of an ordered boundary, allowing the physical dimensions to vary. -/
abbrev BoundaryLayout.Config {N : TensorNet} {k : ℕ} (L : BoundaryLayout N k) :=
  (i : Fin k) → Fin (N.dims (L.legs i).val)

/-- Recover the network's native open-leg assignment from an ordered coordinate tuple. -/
def BoundaryLayout.assignment {N : TensorNet} {k : ℕ} (L : BoundaryLayout N k) :
    L.Config ≃ ((o : OpenLeg N) → Fin (N.dims o.val)) :=
  Equiv.piCongrLeft (fun o => Fin (N.dims o.val)) L.legs

/-- The network output in its native orthonormal computational basis. -/
def boundaryState (N : TensorNet) :
    EuclideanSpace ℂ ((o : OpenLeg N) → Fin (N.dims o.val)) :=
  WithLp.toLp 2 (netContract N)

/-- The network output in the computational basis specified by an ordered boundary. -/
def orderedBoundaryState {N : TensorNet} {k : ℕ} (L : BoundaryLayout N k) :
    EuclideanSpace ℂ L.Config :=
  WithLp.toLp 2 (fun x => netContract N (L.assignment x))

/-- Changing the order of the boundary legs preserves every coefficient after transport. -/
theorem ordered_boundary_state_reindex {N : TensorNet} {k m : ℕ}
    (L : BoundaryLayout N k) (M : BoundaryLayout N m) (x : L.Config) :
    orderedBoundaryState M ((L.assignment.trans M.assignment.symm) x) =
      orderedBoundaryState L x := by
  change netContract N (M.assignment (M.assignment.symm (L.assignment x))) =
    netContract N (L.assignment x)
  rw [Equiv.apply_symm_apply]

/-- Any ordering gives the same Euclidean norm as the native boundary. -/
theorem norm_ordered_boundary_state {N : TensorNet} {k : ℕ} (L : BoundaryLayout N k) :
    ‖orderedBoundaryState L‖ = ‖boundaryState N‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (L.assignment.sum_comp (fun x => ‖netContract N x‖ ^ 2))

/-- The Euclidean norm of a vertex's full coefficient table. -/
def siteHilbertNorm (N : TensorNet) (v : Fin N.nv) : ℝ :=
  ‖(WithLp.toLp 2 (N.tensor v) :
    EuclideanSpace ℂ ((h : {h : Fin N.nh // N.site h = v}) → Fin (N.dims h.val)))‖

/-- Each virtual assignment chooses one index per internal edge, including self-loops. -/
theorem card_internal_assignments (N : TensorNet) :
    Fintype.card ((i : InternalEdge N) → Fin (N.dims i.val)) =
      ∏ i : InternalEdge N, N.dims i.val := by
  simp only [Fintype.card_pi, Fintype.card_fin]

/-- Reading all vertex ports recovers the open assignments and the shared internal assignments. -/
private theorem site_assignments_injective (N : TensorNet) :
    Function.Injective
      (fun p : ((o : OpenLeg N) → Fin (N.dims o.val)) ×
          ((i : InternalEdge N) → Fin (N.dims i.val)) =>
        fun (v : Fin N.nv) (h : {h : Fin N.nh // N.site h = v}) =>
          portValue N p.1 p.2 h.val) := by
  intro a b hab
  apply Prod.ext
  · funext o
    have he := congrFun (congrFun hab (N.site o.val)) ⟨o.val, rfl⟩
    change portValue N a.1 a.2 o.val = portValue N b.1 b.2 o.val at he
    rw [portValue_of_partner_none _ _ _ o.property,
      portValue_of_partner_none _ _ _ o.property] at he
    exact he
  · funext i
    obtain ⟨j, k, hk, hlt⟩ := i
    have he := congrFun (congrFun hab (N.site j)) ⟨j, rfl⟩
    change portValue N a.1 a.2 j = portValue N b.1 b.2 j at he
    rw [portValue_of_partner_eq _ _ j k hk hlt, portValue_of_partner_eq _ _ j k hk hlt] at he
    exact he

/-- The norm squared of the entire output is at most the number of internal assignments
times the product of squared local Euclidean norms. The bound also applies to empty networks,
zero-dimensional bonds and self-loops. -/
theorem norm_boundary_state_sq_le (N : TensorNet) :
    ‖boundaryState N‖ ^ 2 ≤
      (Fintype.card ((i : InternalEdge N) → Fin (N.dims i.val)) : ℝ) *
        ∏ v, siteHilbertNorm N v ^ 2 := by
  classical
  let B := (o : OpenLeg N) → Fin (N.dims o.val)
  let I := (i : InternalEdge N) → Fin (N.dims i.val)
  let A := (v : Fin N.nv) → (h : {h : Fin N.nh // N.site h = v}) → Fin (N.dims h.val)
  let read (p : B × I) : A := fun _ h => portValue N p.1 p.2 h.val
  let weight (a : A) : ℝ := ∏ v, ‖N.tensor v (a v)‖ ^ 2
  have hweight (a : A) : 0 ≤ weight a :=
    Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hcoef (x : B) :
      ‖netContract N x‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i : I, weight (read (x, i)) := by
    let f (i : I) : ℂ := ∏ v, N.tensor v (read (x, i) v)
    calc
      ‖netContract N x‖ ^ 2 = ‖∑ i, f i‖ ^ 2 := rfl
      _ ≤ (∑ i, ‖f i‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2
          (norm_sum_le _ _)
      _ ≤ (Fintype.card I : ℝ) * ∑ i, ‖f i‖ ^ 2 := by
        simpa only [Finset.card_univ] using
          (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖f i‖))
      _ = _ := by simp only [f, weight, norm_prod, Finset.prod_pow]
  have hrestrict : (∑ x : B, ∑ i : I, weight (read (x, i))) ≤ ∑ a : A, weight a := by
    rw [← Fintype.sum_prod_type (fun p : B × I => weight (read p))]
    have hread : Function.Injective read := site_assignments_injective N
    rw [← Finset.sum_image (f := weight) (s := Finset.univ) (g := read) hread.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hweight a
  calc
    ‖boundaryState N‖ ^ 2 = ∑ x : B, ‖netContract N x‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq _
    _ ≤ ∑ x : B, (Fintype.card I : ℝ) * ∑ i : I, weight (read (x, i)) :=
      Finset.sum_le_sum fun x _ => hcoef x
    _ ≤ (Fintype.card I : ℝ) * ∑ a : A, weight a := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hrestrict (Nat.cast_nonneg _)
    _ = _ := by
      change (Fintype.card I : ℝ) * (∑ a : A, ∏ v, ‖N.tensor v (a v)‖ ^ 2) = _
      rw [← Fintype.prod_sum (fun v x => ‖N.tensor v x‖ ^ 2)]
      simp only [siteHilbertNorm, EuclideanSpace.norm_sq_eq]
      rfl

/-- An open leg of dimension zero forces the entire output vector to vanish. -/
theorem boundary_state_eq_zero_of_zero_open_dim (N : TensorNet) (o : OpenLeg N)
    (h : N.dims o.val = 0) : boundaryState N = 0 := by
  apply PiLp.ext
  intro x
  exact Fin.elim0 ((x o).cast h)

/-- A zero-dimensional internal bond forces every coefficient of the output to vanish. -/
theorem boundary_state_eq_zero_of_zero_bond_dim (N : TensorNet) (i : InternalEdge N)
    (h : N.dims i.val = 0) : boundaryState N = 0 := by
  have : IsEmpty ((i : InternalEdge N) → Fin (N.dims i.val)) :=
    ⟨fun x => Fin.elim0 ((x i).cast h)⟩
  apply PiLp.ext
  intro x
  change netContract N x = 0
  simp [netContract]

end Qatlib.Concepts.TensorNetwork.TensorNetDefs
