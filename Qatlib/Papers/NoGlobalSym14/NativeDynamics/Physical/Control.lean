/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Plane
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Constants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite residual disappears on the search time scale

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open ScalarModels
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : (i : ℕ) → SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj]
variable {N K L M : ℕ → ℕ} {T γ p : ℕ → ℝ}

namespace Cells

/-- Exact marked component of c in terms of the scalar approximation
of Section 2 and the omitted relative factor of (8). -/
theorem marked_component {n k m : ℕ} (hn : 0 < n) (hk : 0 < k) (hm : 0 < m) (l : ℕ) :
    axis k l m 0 = factor n k l m * overlap n k l m := by
  change coefficient k l m * (separation k l m/Real.sqrt k) = _
  rw [factor,overlap,case2Overlap]
  field_simp

/-- The exact marked overlap tends to one. -/
theorem axis_limit (h : family G N K L M) :
    Tendsto (fun i => axis (K i) (L i) (M i) 0) atTop (𝓝 1) := by
  have ht := (factor_limit h).mul (overlap_limit h)
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [h.2] with i hi
  obtain ⟨_,hk,hb,hm⟩ := hi
  exact (marked_component (by omega) hk hm _).symm

/-- The small third coordinate vanishes for actual graph families. -/
theorem coefficient_limit (h : family G N K L M) :
    Tendsto (fun i => coefficient (K i) (L i) (M i)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => Real.sqrt (1-(axis (K i) (L i) (M i) 0)^2)) atTop (𝓝 0) := by
    simpa using (((axis_limit h).pow 2).const_sub 1).sqrt
  refine ht.congr' ?_
  filter_upwards [h.2] with i hi
  have he := (orthonormal hi.2.1 (L i) (M i)).2.2
  have hh : 1 - (axis (K i) (L i) (M i) 0)^2 = coefficient (K i) (L i) (M i)^2 := by
    simp [axis,dotProduct,Fin.sum_univ_three] at he ⊢
    linarith
  rw [hh,Real.sqrt_sq (coefficient_pos hi.2.1 _ _).le]

/-- An exact conversion from the finite coupling to scaled frequency. -/
theorem strength_eq {n : ℕ} (hn : 0 < n) (k m : ℕ) :
    strength n k m * Real.sqrt n = gammaC2 k n m*k :=
  div_mul_cancel₀ _ (by positivity)

/-- The compression has the same leading half-gap as the displayed
two-level approximation derived from it. -/
theorem split_limit (h : family G N K L M) :
    Tendsto (fun i => splitting (N i) (K i) (L i) (M i) * Real.sqrt (N i))
      atTop (𝓝 1) := by
  have ht := (rate_limit h).mul (axis_limit h)
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [h.1.eventually (eventually_gt_atTop 0)] with i hi
  rw [splitting,mul_right_comm (strength _ _ _),strength_eq hi]

/-- The component leaving the projected plane incurs vanishing error
after a full square-root observation time. -/
theorem leakage_limit (h : family G N K L M) :
    Tendsto (fun i => Real.sqrt (N i) *
      (strength (N i) (K i) (M i)*coefficient (K i) (L i) (M i))) atTop (𝓝 0) := by
  have ht := (rate_limit h).mul (coefficient_limit h)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.1.eventually (eventually_gt_atTop 0)] with i hi
  rw [← mul_assoc,mul_comm (Real.sqrt (N i)),strength_eq hi]

end Cells

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
