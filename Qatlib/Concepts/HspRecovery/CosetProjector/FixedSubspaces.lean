/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible

/-!
# Weak Fourier label weights and subgroup invariants

The subgroup average projects onto the invariant subspace of the restricted
representation. For a normal subgroup and an irreducible representation those
invariants are the whole space when the subgroup is in the kernel, and zero
otherwise. The weak label weight uses the dimension of the invariant space.
-/

@[expose] public section

namespace Qatlib.Concepts.HspRecovery.CosetProjector

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The subgroup-average endomorphism is a projection onto the fixed vectors. -/
theorem subgroup_average_isProj (H : Subgroup G) [Fintype H]
    [Invertible (Fintype.card H : ℂ)] (ρ : Representation ℂ G V) :
    LinearMap.IsProj (Representation.invariants (ρ.comp H.subtype))
      (Representation.averageMap (ρ.comp H.subtype)) :=
  Representation.isProj_averageMap (ρ.comp H.subtype)

/-- The fixed space is the whole representation exactly when the subgroup is in its kernel. -/
theorem invariants_eq_top_iff (H : Subgroup G) (ρ : Representation ℂ G V) :
    Representation.invariants (ρ.comp H.subtype) = ⊤ ↔ H ≤ ρ.ker := by
  constructor
  · intro h g hg
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ Representation.invariants (ρ.comp H.subtype) := by
      rw [h]
      exact Submodule.mem_top
    exact hv ⟨g, hg⟩
  · intro h
    apply top_unique
    intro v _
    exact fun g => by
      change ρ (g : G) v = v
      rw [show ρ (g : G) = 1 from h g.property]
      rfl

/-- For a normal subgroup, irreducibility forces the restricted invariants to be all or zero. -/
theorem normal_invariants_eq_bot_of_not_le_ker (H : Subgroup G) [H.Normal]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ] (h : ¬ H ≤ ρ.ker) :
    Representation.invariants (ρ.comp H.subtype) = ⊥ := by
  let W : Subrepresentation ρ :=
    ⟨Representation.invariants (ρ.comp H.subtype),
      fun g => Representation.le_comap_invariants ρ H g⟩
  rcases eq_bot_or_eq_top W with hbot | htop
  · exact congrArg Subrepresentation.toSubmodule hbot
  · exact (h ((invariants_eq_top_iff H ρ).mp
      (congrArg Subrepresentation.toSubmodule htop))).elim

/-- The weak Fourier label weight in the fixed-space form of the sampling law. -/
noncomputable def weakLabelWeight (H : Subgroup G) (ρ : Representation ℂ G V) : ℝ :=
  (Module.finrank ℂ V : ℝ) *
    (Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) : ℝ) / H.index

/-- A representation killing the subgroup has weight equal to its squared dimension
divided by the subgroup index. -/
theorem weakLabelWeight_of_le_ker (H : Subgroup G) (ρ : Representation ℂ G V)
    (h : H ≤ ρ.ker) :
    weakLabelWeight H ρ = (Module.finrank ℂ V : ℝ) ^ 2 / H.index := by
  rw [weakLabelWeight, (invariants_eq_top_iff H ρ).mpr h, finrank_top, pow_two]

/-- For a normal subgroup, an irreducible representation outside the kernel condition
has zero weak label weight. -/
theorem weakLabelWeight_eq_zero_of_not_le_ker (H : Subgroup G) [H.Normal]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ] (h : ¬ H ≤ ρ.ker) :
    weakLabelWeight H ρ = 0 := by
  rw [weakLabelWeight, normal_invariants_eq_bot_of_not_le_ker H ρ h, finrank_bot]
  simp

end Qatlib.Concepts.HspRecovery.CosetProjector
