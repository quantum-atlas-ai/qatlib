/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.DifferentiatedHierarchy
public import Qatlib.Papers.SwitchAdiab12.MainResults.HamiltonianBound

@[expose] public section

/-!
# The lower-order terms in the differentiated commutator

In [ElgartHagedorn2012SwitchAdiab, (II.2a)] the term where no
derivative hits H is the unknown commutator. Its norm is controlled by the
full derivative and a finite sum of lower derivatives.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch

open Filter Set

open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : Branch E)

open Majorant Finset

private theorem comm_le {B : Type*} [NormedRing B] {X Y : B} {a b : ℝ}
    (hx : ‖X‖ ≤ a) (hy : ‖Y‖ ≤ b) : ‖X * Y - Y * X‖ ≤ 2 * a * b := by
  calc
    _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ = 2 * ‖X‖ * ‖Y‖ := by ring
    _ ≤ 2 * a * b := by
      have ha := (norm_nonneg _).trans hx
      gcongr

/-- The commutator of H with the kth derivative of the nth coefficient is
controlled by the derivatives of H, the lower derivatives of this same
coefficient, and the kth derivative of the full commutator. -/
theorem commutator_estimate (α ρ : ℝ) (s : ℝ) (n k : ℕ)
    (hh : ∀ l, 1 ≤ l → ‖iteratedDeriv l A.H s‖ ≤ input α ρ l)
    (ih : ∀ l < k, ‖iteratedDeriv l (A.B n) s‖ ≤ bound α ρ A.gap n l) :
    let X := iteratedDeriv k (A.B n) s
    A.gap⁻¹ * ‖A.H s * X - X * A.H s‖ ≤ cost α ρ A.gap n k +
      A.gap⁻¹ * ‖iteratedDeriv k (fun t => A.H t * A.B n t - A.B n t * A.H t) s‖ := by
  let F (j : ℕ) := k.choose (j + 1) •
    (iteratedDeriv (j + 1) A.H s * iteratedDeriv (k - (j + 1)) (A.B n) s -
      iteratedDeriv (k - (j + 1)) (A.B n) s * iteratedDeriv (j + 1) A.H s)
  let X := iteratedDeriv k (A.B n) s
  let Y := iteratedDeriv k (fun t => A.H t * A.B n t - A.B n t * A.H t) s
  have he : A.H s * X - X * A.H s = Y - ∑ j ∈ range k, F j := by
    have ht : Y = (∑ j ∈ range k, F j) + (A.H s * X - X * A.H s) :=
      A.differentiated_commutator n k s
    rw [ht, add_sub_cancel_left]
  change A.gap⁻¹ * ‖A.H s * X - X * A.H s‖ ≤ cost α ρ A.gap n k + A.gap⁻¹ * ‖Y‖
  rw [he, cost, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr A.gap_pos.le)
  refine (norm_sub_le _ _).trans ?_
  rw [add_comm ‖Y‖]
  refine add_le_add_left ((norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)) _
  have hl := mem_range.mp hj
  unfold F
  exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left
    (comm_le (hh (j + 1) (by omega)) (ih _ (by omega))) (Nat.cast_nonneg _))

/-- The full Hamiltonian commutator with the zeroth coefficient vanishes
identically, so its derivatives contribute no source term at any order. -/
theorem zero_target (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun t => A.H t * A.B 0 t - A.B 0 t * A.H t) s = 0 := by
  rw [funext A.commutator_zero]
  simp

end Qatlib.Papers.SwitchAdiab12.MainResults.Spectral.Branch
