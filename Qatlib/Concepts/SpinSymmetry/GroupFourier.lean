/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Module.NatInt

/-!
# Finite character sectors of a symmetry action

The one-dimensional character projector of
[Whitfield, §III](https://arxiv.org/abs/1306.1147v1) is expressed as an inverse-character
weighted average of a finite complex-linear action. The average acts on actual state
vectors and is the identity on its character sector. Higher-dimensional irreducible
representations and circuit synthesis require additional data.
-/

@[expose] public section

namespace Qatlib.Concepts.SpinSymmetry

open scoped BigOperators

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]

/-- The inverse-character weighted average of a finite group action. -/
noncomputable def characterProjector (ρ : G →* Module.End ℂ V) (χ : G →* ℂ) :
    Module.End ℂ V :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, χ g⁻¹ • ρ g

omit [Group G] in
/-- Reindex a finite state sum after extracting the common change of its scalar weights. -/
private theorem reweighted_sum (e : G ≃ G) (w : G → ℂ) (v : G → V) (c : ℂ)
    (hw : ∀ g, w g = c * w (e g)) :
    (∑ g : G, w g • v (e g)) = c • ∑ g : G, w g • v g := by
  rw [Finset.smul_sum]
  calc
    (∑ g : G, w g • v (e g)) = ∑ g : G, c • (w (e g) • v (e g)) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [hw g, mul_smul]
    _ = ∑ g : G, c • (w g • v g) := e.sum_comp (fun g => c • (w g • v g))

/-- A projected vector transforms by the specified character under the actual action. -/
theorem character_projector_range (ρ : G →* Module.End ℂ V) (χ : G →* ℂ) (h : G) (v : V) :
    ρ h (characterProjector ρ χ v) = χ h • characterProjector ρ χ v := by
  have hw (g : G) : χ g⁻¹ = χ h * χ ((Equiv.mulLeft h) g)⁻¹ := by
    change χ g⁻¹ = χ h * χ (h * g)⁻¹
    rw [mul_inv_rev, map_mul, mul_left_comm, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have hs := reweighted_sum (Equiv.mulLeft h) (fun g => χ g⁻¹) (fun g => ρ g v) (χ h) hw
  change (∑ g : G, χ g⁻¹ • ρ (h * g) v) = χ h • ∑ g : G, χ g⁻¹ • ρ g v at hs
  simp only [characterProjector, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum, ← Module.End.mul_apply, ← map_mul]
  change (Fintype.card G : ℂ)⁻¹ • (∑ g : G, χ g⁻¹ • ρ (h * g) v) = _
  rw [hs, smul_smul, smul_smul, mul_comm]

/-- A vector in the specified character sector is fixed by its projector. -/
theorem character_projector_fixes (ρ : G →* Module.End ℂ V) (χ : G →* ℂ) (v : V)
    (hv : ∀ h : G, ρ h v = χ h • v) : characterProjector ρ χ v = v := by
  have : Nonempty G := ⟨1⟩
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have hs (g : G) : χ g⁻¹ * χ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  simp only [characterProjector, LinearMap.smul_apply, LinearMap.sum_apply, hv, smul_smul, hs,
    one_smul, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The average is a projection, with fixed points exactly the chosen symmetry sector. -/
theorem character_projector_fixed_iff (ρ : G →* Module.End ℂ V) (χ : G →* ℂ) (v : V) :
    characterProjector ρ χ v = v ↔ ∀ h, ρ h v = χ h • v := by
  constructor
  · intro hv h
    simpa only [hv] using character_projector_range ρ χ h v
  · exact character_projector_fixes ρ χ v

/-- Applying the group average twice has the same effect as one projection. -/
theorem character_projector_idempotent (ρ : G →* Module.End ℂ V) (χ : G →* ℂ) :
    characterProjector ρ χ * characterProjector ρ χ = characterProjector ρ χ := by
  ext v
  exact character_projector_fixes ρ χ _ (fun h => character_projector_range ρ χ h v)

/-- Acting before the projection also has the corresponding scalar action. -/
theorem character_projector_action (ρ : G →* Module.End ℂ V) (χ : G →* ℂ)
    (h : G) (v : V) :
    characterProjector ρ χ (ρ h v) = χ h • characterProjector ρ χ v := by
  have hw (g : G) : χ g⁻¹ = χ h * χ ((Equiv.mulRight h) g)⁻¹ := by
    change χ g⁻¹ = χ h * χ (g * h)⁻¹
    rw [mul_inv_rev, map_mul, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hs := reweighted_sum (Equiv.mulRight h) (fun g => χ g⁻¹) (fun g => ρ g v) (χ h) hw
  change (∑ g : G, χ g⁻¹ • ρ (g * h) v) = χ h • ∑ g : G, χ g⁻¹ • ρ g v at hs
  simp only [characterProjector, LinearMap.smul_apply, LinearMap.sum_apply,
    ← Module.End.mul_apply, ← map_mul]
  change (Fintype.card G : ℂ)⁻¹ • (∑ g : G, χ g⁻¹ • ρ (g * h) v) = _
  rw [hs, smul_smul, smul_smul, mul_comm]

/-- Character values that differ at a group element give projections of zero composition. -/
theorem character_projector_disjoint (ρ : G →* Module.End ℂ V) (χ ψ : G →* ℂ)
    (h : G) (hne : χ h ≠ ψ h) :
    characterProjector ρ χ * characterProjector ρ ψ = 0 := by
  ext v
  change characterProjector ρ χ (characterProjector ρ ψ v) = 0
  have hh := character_projector_action ρ χ h (characterProjector ρ ψ v)
  rw [character_projector_range ρ ψ h v, map_smul] at hh
  have hz : (ψ h - χ h) • characterProjector ρ χ (characterProjector ρ ψ v) = 0 := by
    rw [sub_smul, hh, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne.symm)

end Qatlib.Concepts.SpinSymmetry
