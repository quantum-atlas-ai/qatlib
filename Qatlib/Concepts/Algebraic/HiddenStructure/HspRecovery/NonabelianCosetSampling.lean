/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Pi
public import Qatlib.Foundations.Information.Statistics.BornMetrics.EventProbability
public import Qatlib.Foundations.Math.Algebra.FiniteGroups.HiddenCosets.OracleFibers
import Mathlib.Tactic.Group

/-!
# Nonabelian coset sampling and normal quotients

The hidden-subgroup promise identifies oracle fibers with left cosets. Postselecting
an oracle value gives the standard normalized uniform coset state. A normal subgroup
contained in the hidden subgroup may be quotiented out while preserving the promise.
The normal core is detected by simultaneous left-translation invariance for all
cosets, either in computational-basis probabilities or in full Fourier amplitudes.
-/

@[expose] public section

namespace Qatlib.Concepts.HspRecovery.NonabelianCosetSampling

open Qatlib Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.FiniteGroups.HiddenCosets (Hides)
open scoped BigOperators

variable {G L : Type*} [Group G]

/-- A hidden-subgroup oracle descends along every contained normal subgroup. -/
def quotientOracle {f : G → L} {H N : Subgroup G}
    (hidden : Hides H f) (contained : N ≤ H) : G ⧸ N → L :=
  Quotient.lift f fun x y eqCoset =>
    (hidden x y).2 (contained (QuotientGroup.leftRel_apply.mp eqCoset))

/-- Evaluation of the descended oracle on a representative. -/
@[simp] theorem quotientOracle_mk {f : G → L} {H N : Subgroup G}
    (hidden : Hides H f) (contained : N ≤ H) (x : G) :
    quotientOracle hidden contained (x : G ⧸ N) = f x := rfl

/-- Membership in the image of a subgroup is reflected by the quotient map
when the subgroup contains its kernel. -/
theorem mk_mem_map_iff {H N : Subgroup G} [N.Normal] (contained : N ≤ H) (x : G) :
    QuotientGroup.mk' N x ∈ H.map (QuotientGroup.mk' N) ↔ x ∈ H := by
  constructor
  · rintro ⟨y, hy, eq⟩
    obtain ⟨z, hz, rfl⟩ := (QuotientGroup.mk'_eq_mk' N).1 eq
    exact H.mul_mem hy (contained hz)
  · exact fun hx => ⟨x, hx, rfl⟩

/-- The quotient oracle hides the image of the original subgroup. -/
theorem quotientOracle_hides {f : G → L} {H N : Subgroup G} [N.Normal]
    (hidden : Hides H f) (contained : N ≤ H) :
    Hides (H.map (QuotientGroup.mk' N)) (quotientOracle hidden contained) := by
  intro x y
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N y
  change f a = f b ↔ (QuotientGroup.mk' N a)⁻¹ * QuotientGroup.mk' N b ∈ _
  rw [← map_inv, ← map_mul, mk_mem_map_iff contained]
  exact hidden a b

/-- Removing the normal core leaves a subgroup with trivial normal core in the quotient. -/
theorem normalCore_map_normalCore (H : Subgroup G) :
    (H.map (QuotientGroup.mk' H.normalCore)).normalCore = ⊥ := by
  ext x
  constructor
  · intro hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H.normalCore x
    apply Subgroup.mem_bot.mpr
    change (g : G ⧸ H.normalCore) = 1
    apply (QuotientGroup.eq_one_iff g).2
    intro a
    have image := hx (QuotientGroup.mk' H.normalCore a)
    rw [← map_inv, ← map_mul, ← map_mul] at image
    exact (mk_mem_map_iff H.normalCore_le _).1 image
  · intro hx
    rw [Subgroup.mem_bot.mp hx]
    exact Subgroup.one_mem _

section States

/-- Embed the uniform subgroup state into the coordinate set of the left coset. -/
noncomputable def cosetAmplitude (H : Subgroup G) [Fintype H] (u x : G) : ℂ := by
  classical
  exact if u⁻¹ * x ∈ H then Uniform H 1 else 0

/-- The embedded uniform state's support is exactly the selected left coset. -/
theorem cosetAmplitude_ne_zero_iff (H : Subgroup G) [Fintype H] (u x : G) :
    cosetAmplitude H u x ≠ 0 ↔ u⁻¹ * x ∈ H := by
  classical
  have card_pos : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have nonzero : Uniform H 1 ≠ 0 := by
    unfold Uniform
    exact inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 card_pos).ne')
  by_cases mem : u⁻¹ * x ∈ H <;> simp [cosetAmplitude, mem, nonzero]

/-- The conditional input amplitude after observing the oracle value at the representative. -/
noncomputable def postselectedAmplitude (f : G → L) (H : Subgroup G) [Fintype H]
    (u x : G) : ℂ := by
  classical
  exact if f u = f x then Uniform H 1 else 0

/-- The oracle fiber state agrees with the embedded uniform coset state. -/
theorem postselectedAmplitude_eq {f : G → L} {H : Subgroup G} [Fintype H]
    (hidden : Hides H f) (u : G) :
    postselectedAmplitude f H u = cosetAmplitude H u := by
  classical
  funext x
  simp only [postselectedAmplitude, cosetAmplitude, hidden u x]

/-- The conditional amplitude vector has squared Euclidean norm one. -/
theorem postselectedAmplitude_normalized [Fintype G] {f : G → L} {H : Subgroup G}
    [Fintype H] (hidden : Hides H f) (u : G) : Normalized (postselectedAmplitude f H u) := by
  classical
  rw [postselectedAmplitude_eq hidden]
  unfold Normalized
  calc
    _ = ∑ x : G, ‖cosetAmplitude H u (u * x)‖ ^ 2 :=
      (Fintype.sum_equiv (Equiv.mulLeft u) _ _ (fun _ => rfl)).symm
    _ = ∑ x : G, if x ∈ H then (Fintype.card H : ℝ)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ H
      · simpa [cosetAmplitude, hx, BornProb] using bornProb_uniform (1 : H)
      · simp [cosetAmplitude, hx]
    _ = ∑ _ : H, (Fintype.card H : ℝ)⁻¹ := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) _
    _ = 1 := by simp [Fintype.card_ne_zero]

/-- A left translation fixes a coset state exactly when its conjugate lies in the subgroup. -/
theorem left_translate_amplitude_iff (H : Subgroup G) [Fintype H] (u g : G) :
    (∀ x, cosetAmplitude H u (g * x) = cosetAmplitude H u x) ↔
      u⁻¹ * g * u ∈ H := by
  constructor
  · intro invariant
    have atRep : cosetAmplitude H u u ≠ 0 :=
      (cosetAmplitude_ne_zero_iff H u u).2 (by simp)
    rw [← invariant u] at atRep
    simpa only [mul_assoc] using (cosetAmplitude_ne_zero_iff H u (g * u)).1 atRep
  · intro mem x
    classical
    have factor : u⁻¹ * (g * x) = (u⁻¹ * g * u) * (u⁻¹ * x) := by group
    have same : u⁻¹ * (g * x) ∈ H ↔ u⁻¹ * x ∈ H := by
      rw [factor]
      constructor
      · intro hx
        simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem mem) hx
      · exact H.mul_mem mem
    simp only [cosetAmplitude, same]

/-- The kernel of the left action on the whole normalized coset family is the normal core. -/
theorem normalCore_iff_amplitude_invariant (H : Subgroup G) [Fintype H] (g : G) :
    g ∈ H.normalCore ↔
      ∀ u x, cosetAmplitude H u (g * x) = cosetAmplitude H u x := by
  change (∀ a : G, a * g * a⁻¹ ∈ H) ↔ _
  constructor
  · intro core u
    apply (left_translate_amplitude_iff H u g).2
    simpa using core u⁻¹
  · intro invariant a
    simpa using (left_translate_amplitude_iff H a⁻¹ g).1 (invariant a⁻¹)

/-- Computational-basis probabilities of all cosets also detect the normal core.
The probability on the representative itself detects any translate that changes the support. -/
theorem normalCore_iff_basis_mass_invariant (H : Subgroup G) [Fintype H] (g : G) :
    g ∈ H.normalCore ↔ ∀ u x,
      ‖cosetAmplitude H u (g * x)‖ ^ 2 = ‖cosetAmplitude H u x‖ ^ 2 := by
  constructor
  · intro core u x
    rw [(normalCore_iff_amplitude_invariant H g).1 core u x]
  · intro invariant a
    let u := a⁻¹
    have base : cosetAmplitude H u u ≠ 0 :=
      (cosetAmplitude_ne_zero_iff H u u).2 (by simp)
    have shifted : cosetAmplitude H u (g * u) ≠ 0 := by
      intro zero
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr base)
        (by simpa [zero] using (invariant u u).symm)
    have mem := (cosetAmplitude_ne_zero_iff H u (g * u)).1 shifted
    simpa [u, mul_assoc] using mem

/-- Full amplitudes in any invertible Fourier coordinates preserve the normal-core test. -/
theorem normalCore_iff_fourier_invariant (H : Subgroup G) [Fintype H] (g : G)
    (fourier : (G → ℂ) ≃ₗ[ℂ] (L → ℂ)) :
    g ∈ H.normalCore ↔ ∀ u,
      fourier (fun x => cosetAmplitude H u (g * x)) = fourier (cosetAmplitude H u) := by
  rw [normalCore_iff_amplitude_invariant]
  constructor
  · intro invariant u
    exact congrArg fourier (funext (invariant u))
  · intro invariant u x
    exact congrFun (fourier.injective (invariant u)) x

end States

end Qatlib.Concepts.HspRecovery.NonabelianCosetSampling
