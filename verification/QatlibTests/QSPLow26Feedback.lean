/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QSPLow26.MainResults.FeedbackRealization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two-port feedback consumer

A swap between two Euclidean registers realizes a diagonal transfer. The two ports have distinct
nonzero interior tags and both have unit boundary tag. Both catalyst components are returned.
-/

open scoped InnerProductSpace BigOperators
open Qatlib.Papers.QSPLow26.MainResults

private abbrev Register := EuclideanSpace ℂ (Fin 2)
private abbrev Junction := WithLp 2 (Register × Register)

/-- The system exchanges the public and private registers. -/
private noncomputable def swapJunction : Junction ≃ₗᵢ[ℂ] Junction :=
  ((WithLp.linearEquiv 2 ℂ _).trans
    ((LinearEquiv.prodComm ℂ Register Register).trans (WithLp.linearEquiv 2 ℂ _).symm)
  ).isometryOfInner (by
    intro x y
    change ⟪x.snd, y.snd⟫_ℂ + ⟪x.fst, y.fst⟫_ℂ = ⟪x.fst, y.fst⟫_ℂ + ⟪x.snd, y.snd⟫_ℂ
    exact add_comm _ _)

/-- The interior tags are `i / 2` and `1 / 4`, and the boundary tags are both one. -/
private noncomputable def tag (boundary : Bool) (j : Fin 2) : ℂ :=
  if boundary then 1 else if j = 0 then Complex.I / 2 else 1 / 4

/-- The diagonal two-port query with identity oracle at each port. -/
private noncomputable def query (boundary : Bool) : Register →L[ℂ] Register :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun j => tag boundary j * v j)
      map_add' := fun _ _ => PiLp.ext fun j => mul_add (tag boundary j) _ _
      map_smul' := fun c _ => PiLp.ext fun j => mul_left_comm (tag boundary j) c _ }

/-- Each port is multiplied by its own tag. -/
private theorem query_apply (boundary : Bool) (v : Register) (j : Fin 2) :
    query boundary v j = tag boundary j * v j := rfl

/-- The swap realizes the transfer given by the two-port query with the input as catalyst. -/
private theorem swap_realizes : RealizesFeedback swapJunction query query
    (fun _ => ContinuousLinearMap.id ℂ Register) := by
  intro ξ x
  rfl

/-- The two nonzero interior tags each have modulus at most one half. -/
private theorem tag_norm_le (j : Fin 2) : ‖tag false j‖ ≤ 1 / 2 := by
  fin_cases j <;> norm_num [tag, norm_div]

example : ‖query false‖ ≤ 1 :=
  feedback_contractivity swap_realizes false <| by
    refine (query false).opNorm_le_bound zero_le_one fun x => ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [query_apply, norm_mul]
    have hj : ‖tag false j‖ ≤ 1 := (tag_norm_le j).trans (by norm_num)
    have hmul : ‖tag false j‖ * ‖x j‖ ≤ ‖x j‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hj (norm_nonneg (x j))
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hmul 2

example : ∀ ξ, ‖query ξ‖ ≤ 1 :=
  feedback_polydisk_contractive swap_realizes (fun _ => LinearIsometryEquiv.refl ℂ ℂ) tag
    (fun ξ v j => query_apply ξ v j) (by
      intro ξ j
      cases ξ
      · exact (tag_norm_le j).trans (by norm_num)
      · simp [tag])

example : ∃ U : Register ≃ₗᵢ[ℂ] Register, ∀ x, U x = query true x :=
  feedback_boundary_unitary swap_realizes true <| by
    intro v
    have hv : query true v = v := by
      ext j
      simp [query_apply, tag]
    rw [hv]

/-- The probe occupies both ports with different amplitudes. -/
private def probe : Register := WithLp.toLp 2 (fun j => if j = 0 then 1 else Complex.I)

example : query false probe 0 = Complex.I / 2 := by
  simp [query_apply, tag, probe]

example : ⟪probe, probe⟫_ℂ - ⟪query false probe, query true probe⟫_ℂ =
    ∑ j : Fin 2, (1 - star (tag false j) * tag true j) * ⟪probe j, probe j⟫_ℂ :=
  feedback_port_kernel swap_realizes (fun _ => LinearIsometryEquiv.refl ℂ ℂ) tag
    (fun ξ v j => query_apply ξ v j) false true probe probe

example : ∃ U, RealizesFeedback U query query (fun _ => ContinuousLinearMap.id ℂ Register) :=
  (exists_unitary_feedback_iff query query (fun _ => ContinuousLinearMap.id ℂ Register)).mpr
    (feedback_inner_defect swap_realizes)

#print axioms feedback_inner_defect
#print axioms exists_unitary_feedback_iff
#print axioms feedback_contractivity
#print axioms feedback_boundary_unitary
#print axioms feedback_port_kernel
#print axioms feedback_polydisk_contractive
