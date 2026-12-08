/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.GeometryLocalNorm

@[expose] public section

/-!
# Site partitions and phase labels of the six-state lattice

A one-site or two-site physical term acts only on its addressed
particles. The other sites are retained as an unchanged register.
The local gate uses the two spin labels in each active phase.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- The physical register split into one particle and every spectator. -/
def singleSitePartition {n R : ℕ} (a : Site n R) :
    Basis n R ≃ Particle × ({p : Site n R // p ≠ a} → Particle) where
  toFun x := (x a, fun p => x p.val)
  invFun v p := if h : p = a then v.1 else v.2 ⟨p, h⟩
  left_inv x := by
    funext p
    by_cases h : p = a <;> simp [h]
  right_inv v := by
    apply Prod.ext
    · simp
    · funext p
      simp [p.property]

/-- The physical register split into two specified particles and every spectator. -/
def pairSitePartition {n R : ℕ} (a b : Site n R) (hab : a ≠ b) :
    Basis n R ≃ (Particle × Particle) × ({p : Site n R // p ≠ a ∧ p ≠ b} → Particle) where
  toFun x := ((x a, x b), fun p => x p.val)
  invFun v p :=
    if h : p = a then v.1.1
    else if h' : p = b then v.1.2
    else v.2 ⟨p, h, h'⟩
  left_inv x := by
    funext p
    by_cases ha : p = a
    · simp [ha]
    · by_cases hb : p = b <;> simp [ha, hb, Ne.symm hab]
  right_inv v := by
    apply Prod.ext
    · apply Prod.ext
      · simp
      · simp [Ne.symm hab]
    · funext p
      simp [p.property.1, p.property.2]

/-- Spectator equality in a one-particle partition agrees with equality away from its site. -/
theorem single_spectator_iff {n R : ℕ} (a : Site n R) (x y : Basis n R) :
    (singleSitePartition a x).2 = (singleSitePartition a y).2 ↔
      ∀ p : Site n R, p ≠ a → x p = y p := by
  constructor
  · intro h p hp
    exact congrFun h ⟨p, hp⟩
  · intro h
    funext p
    exact h p.val p.property

/-- Spectator equality in a two-particle partition agrees with equality away from both sites. -/
theorem pair_spectator_iff {n R : ℕ} (a b : Site n R) (hab : a ≠ b) (x y : Basis n R) :
    (pairSitePartition a b hab x).2 = (pairSitePartition a b hab y).2 ↔
      ∀ p : Site n R, p ≠ a → p ≠ b → x p = y p := by
  constructor
  · intro h p ha hb
    exact congrFun h ⟨p, ha, hb⟩
  · intro h
    funext p
    exact h p.val p.property.1 p.property.2

/-- The two computational labels in a prescribed active phase are distinct physical particles. -/
def phaseEmbedding (phase : Phase) (h : phase.Active) : Fin 2 ↪ Particle where
  toFun := Particle.withBit phase
  inj' x y he := by
    rw [← particle_bit_with_bit h x, ← particle_bit_with_bit h y, he]

/-- The phase encoder reconstructs the particle exactly when the prescribed phase matches. -/
theorem phase_reencode_iff (phase : Phase) (p : Particle) :
    Particle.withBit phase p.bit = p ↔ p.phase = phase := by
  constructor
  · intro he
    exact (congrArg Particle.phase he).symm.trans (particle_phase_with_bit phase p.bit)
  · intro he
    rw [← he, particle_with_phase_bit]

/-- The spectator bit readback is the left inverse of an active-phase embedding. -/
theorem phase_embedding_bit (phase : Phase) (h : phase.Active) (b : Fin 2) :
    (phaseEmbedding phase h b).bit = b := particle_bit_with_bit h b

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
