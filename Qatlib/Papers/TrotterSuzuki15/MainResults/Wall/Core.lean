/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.SumDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The common punctured space is a core for the actual sum
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
variable {w u : Test δ} {a b : ℝ}
variable {U V : ℝ → Gate Ambient}
variable {z x₁ x₂ y₁ y₂ v₁ v₂ : Ambient} {A : Operator (Test δ)}

/-- The shift I−ix sends the punctured test space onto itself,
since its reciprocal is smooth on the entire real line. -/
theorem onto (w : Test δ) : ∃ u : Test δ, u - fieldOp δ u = w := by
  let r := fun x : ℝ => 1 - (x:ℂ)*Complex.I
  have h (x : ℝ) : r x ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp [r] at hh
  have hs : ContDiff ℝ ∞ (fun x => (r x)⁻¹) :=
    ContDiff.inv (contDiff_const.sub (Complex.ofRealCLM.contDiff.mul contDiff_const)) h
  let v := multiply _ hs w.val
  let u : Test δ := ⟨v,mul_mem (u := fun x => (r x)⁻¹) w.property (fun _ => rfl)⟩
  refine ⟨u,?_⟩
  apply Subtype.ext
  apply Packet.ext
  intro x
  change v x - (x:ℂ)*Complex.I*v x = w.val x
  rw [← one_sub_mul]
  exact mul_inv_cancel_left₀ (h x) _

/-- The shifted test range is dense in the physical space. -/
theorem shifted_dense (hd : 0 < δ) : DenseRange (fun u : Test δ =>
    includeTest δ u - includeTest δ (fieldOp δ u)) := by
  refine (ambient_dense hd).mono ?_
  rintro _ ⟨w,rfl⟩
  obtain ⟨v,hv⟩ := onto w
  exact ⟨v,by dsimp only;rw [← map_sub,hv]⟩

/-- Strong generator differences are orthogonal to their
inputs in the real inner product. -/
theorem pythagoras (h : Velocity target z v₁) :
    ‖z-v₁‖^2 = ‖z‖^2 + ‖v₁‖^2 := by
  unfold Velocity at h
  have hx := h.inner ℂ h
  simp only [(target_realizes 1).2.1,LinearIsometryEquiv.inner_map_map] at hx
  have he := congrArg (RCLike.re (K := ℂ)) (hx.unique (hasDerivAt_const 0 _))
  rw [map_add,map_zero,inner_re_symm v₁ z] at he
  rw [norm_sub_sq (𝕜 := ℂ)]
  linarith

/-- For any strong generator pair, a test packet and its
generator image can be made simultaneously close in norm. -/
theorem graph_approximation (hd : 0 < δ) (h : Velocity target z v₁)
    (he : 0 < ε) : ∃ u : Test δ, dist z (includeTest δ u) < ε ∧
      dist v₁ (includeTest δ (fieldOp δ u)) < ε := by
  obtain ⟨u,hu⟩ := Metric.denseRange_iff.mp (shifted_dense hd) (z-v₁) ε he
  have ht := target_realizes δ
  rw [sum] at ht
  have hx : Velocity target (z - includeTest δ u) (v₁ - includeTest δ (fieldOp δ u)) := by
    unfold Velocity at h ⊢
    simp only [map_sub]
    exact h.sub (ht.2.2.2 u)
  rw [dist_eq_norm,sub_sub_sub_comm] at hu
  have hb := (sq_lt_sq₀ (norm_nonneg _) he.le).mpr hu
  rw [pythagoras hx] at hb
  refine ⟨u,?_⟩
  rw [dist_eq_norm,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) he.le,
    ← sq_lt_sq₀ (norm_nonneg _) he.le]
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hb,
    lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hb⟩

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
