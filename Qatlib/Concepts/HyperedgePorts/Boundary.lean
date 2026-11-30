/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Ports and boundary pairings

[Cornelissen2025GeneralizedWalk], Definitions 5.1 and 5.6.
Each hyperedge has a finite set of ports in the ambient vertex space.
Its flow vanishes off the ports, and its potential agrees there with
the potential of the composite graph.
-/

@[expose] public section

namespace Qatlib.Concepts.HyperedgePorts.Boundary

open scoped BigOperators

/-- Port data for a hyperedge system on a common input domain. -/
structure PortNetwork (E V D : Type) [Fintype V] where
  ports : E → Finset V
  boundary : Finset V
  flow : E → D → V → ℂ
  localPotential : E → D → V → ℂ
  potential : D → V → ℂ
  supported : ∀ e x v, v ∉ ports e → flow e x v = 0
  conserved : ∀ e x, (∑ v, flow e x v) = 0
  constantOnFlow : ∀ e x u v, flow e x u ≠ 0 → flow e x v ≠ 0 →
    localPotential e x u = localPotential e x v
  potentialAgrees : ∀ e x v, v ∈ ports e → localPotential e x v = potential x v

/-- Glued net flow sums all contributions incident to a vertex. The
off-port terms are zero. -/
noncomputable def netFlow {E V D : Type} [Fintype E] [Fintype V]
    (network : PortNetwork E V D) (input : D) (vertex : V) : ℂ :=
  ∑ e, network.flow e input vertex

/-- The composite net flow is conserved over the ambient graph. -/
theorem sum_net_flow_eq_zero {E V D : Type} [Fintype E] [Fintype V]
    (network : PortNetwork E V D) (input : D) :
    (∑ v, netFlow network input v) = 0 := by
  unfold netFlow
  rw [Finset.sum_comm]
  simp [network.conserved]

/-- The complex inner-product pairing of flow and potential at the external ports. -/
noncomputable def boundaryPair {E V D : Type} [Fintype E] [Fintype V]
    (network : PortNetwork E V D) (x y : D) : ℂ :=
  ∑ v ∈ network.boundary, (starRingEnd ℂ) (netFlow network x v) * network.potential y v

/-- The local inner-product pairing, extended by zero off the hyperedge ports. -/
noncomputable def localPair {E V D : Type} [Fintype V]
    (network : PortNetwork E V D) (e : E) (x y : D) : ℂ :=
  ∑ v, (starRingEnd ℂ) (network.flow e x v) * network.localPotential e y v

/-- Vanishing internal flow and common port potentials turn the boundary
pairing into the sum of the local pairings. -/
theorem boundary_pair_eq_sum {E V D : Type} [Fintype E] [Fintype V]
    (network : PortNetwork E V D)
    (internal : ∀ x v, v ∉ network.boundary → netFlow network x v = 0) (x y : D) :
    boundaryPair network x y = ∑ e, localPair network e x y := by
  unfold boundaryPair
  calc
    _ = ∑ v, (starRingEnd ℂ) (netFlow network x v) * network.potential y v :=
      Finset.sum_subset (Finset.subset_univ _) (fun v _ outside => by simp [internal x v outside])
    _ = _ := by
      unfold netFlow localPair
      simp_rw [map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro v _
      by_cases member : v ∈ network.ports e
      · rw [network.potentialAgrees e y v member]
      · simp [network.supported e x v member]

end Qatlib.Concepts.HyperedgePorts.Boundary
