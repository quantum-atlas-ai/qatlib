/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdversarySrch07.AdversarySdp.CircleMaskNorm
public import Qatlib.Papers.AdversarySrch07.AdversarySdp.DualBounds
import Qatlib.Papers.AdversarySrch07.AdversarySdp.CircleRepresentation

@[expose] public section

/-!
# Source adversary witnesses from Toeplitz weights

A feasible point of either primal in [ChildsLee2008], Section 4, gives a real-valued
Hermitian matrix on the original cyclic inputs. Its constant vector has eigenvalue
equal to the paper's objective, and each source query mask is bounded by the
Toeplitz constraint.
-/

set_option autoImplicit false

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Qatlib.Papers.AdversarySrch07.AdversarySdp

open Qatlib.Concepts.GramQueryCore.LowerBoundTools (sourceAdversary)
open Qatlib.Papers.AdversarySrch07.MainResults (ospAdvNeg ospAdvNonneg ospDelta)
open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound (objective toeplitz)

/-- The constant vector converts the row sum into a lower bound on the Euclidean
operator norm of the complex witness used in the Public adversary definitions. -/
theorem objective_le_cyclic_weights_norm (n : ℕ) (hn : 0 < n) (γ : ℕ → ℝ) :
    objective n γ ≤ ‖(cyclicWeights n γ).map Complex.ofRealHom‖ := by
  let Γ := (cyclicWeights n γ).map Complex.ofRealHom
  let c : ℂ := objective n γ
  let u : Fin (2 * n) → ℂ := fun _ => 1
  let U : EuclideanSpace ℂ (Fin (2 * n)) := WithLp.toLp 2 u
  have hmul : Γ *ᵥ u = c • u := by
    funext x
    calc
      (Γ *ᵥ u) x = ∑ y, Complex.ofRealHom (cyclicWeights n γ x y) := by
        simp [Γ, u, Matrix.mulVec, dotProduct]
      _ = Complex.ofRealHom (∑ y, cyclicWeights n γ x y) := (map_sum _ _ _).symm
      _ = (c • u) x := by
        rw [cyclic_weights_row_sum n hn γ]
        simp [c, u]
  have hnorm := Matrix.l2_opNorm_mulVec Γ U
  change ‖(WithLp.toLp 2 (Γ *ᵥ u) : EuclideanSpace ℂ (Fin (2 * n)))‖ ≤ ‖Γ‖ * ‖U‖ at hnorm
  rw [hmul, WithLp.toLp_smul, norm_smul] at hnorm
  have hu : u ≠ 0 := by
    intro h
    have hz := congrFun h (circleOrigin hn)
    simp [u] at hz
  have hU : 0 < ‖U‖ := norm_pos_iff.mpr fun h =>
    hu ((WithLp.toLp_eq_zero (p := 2) (x := u)).mp h)
  have hc : ‖c‖ ≤ ‖Γ‖ := le_of_mul_le_mul_right hnorm hU
  calc
    objective n γ ≤ |objective n γ| := le_abs_self _
    _ = ‖c‖ := by
      change |objective n γ| = ‖(objective n γ : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := hc

/-- The complex lift meets the source Hermiticity, reality, diagonal, and query
constraints whenever the real Toeplitz matrix is a contraction. -/
private theorem cyclic_source_constraints (n : ℕ) (hn : 0 < n) (γ : ℕ → ℝ)
    (hγ : ‖toeplitz n γ‖ ≤ 1) :
    let Γ := (cyclicWeights n γ).map Complex.ofRealHom
    Γ.IsHermitian ∧ (∀ x y, (Γ x y).im = 0) ∧
      (∀ x y, x = y → Γ x y = 0) ∧
      (∀ j, ‖Γ ⊙ ospDelta n j‖ ≤ 1) := by
  refine ⟨Matrix.IsHermitian.ext ?_, ?_, ?_, ?_⟩
  · intro x y
    change star (Complex.ofReal (cyclicWeights n γ y x)) = Complex.ofReal (cyclicWeights n γ x y)
    rw [cyclic_weights_symm n γ y x]
    simp
  · intro x y
    rfl
  · intro x y hxy
    subst y
    simp [cyclic_weights_diagonal]
  · intro j
    rw [cyclic_weights_mask_norm n hn γ j]
    exact hγ

/-- An admissible cyclic matrix contributes its objective to the supremum of witness norms. -/
private theorem cyclic_objective_le_witness_sup (n : ℕ) (hn : 0 < n) (γ : ℕ → ℝ)
    (feasible : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ → Prop)
    (hw : feasible ((cyclicWeights n γ).map Complex.ofRealHom)) :
    ENNReal.ofReal (objective n γ) ≤ ⨆ A : Subtype feasible, ENNReal.ofReal ‖A.val‖ := by
  let W : Subtype feasible := ⟨_, hw⟩
  exact (ENNReal.ofReal_le_ofReal (objective_le_cyclic_weights_norm n hn γ)).trans
    (le_iSup (fun A : Subtype feasible => ENNReal.ofReal ‖A.val‖) W)

/-- Every feasible point of the nonnegative primal has objective at most the Public
nonnegative source adversary value. -/
theorem primal_objective_le_osp_adv_nonneg (n : ℕ) (hn : 0 < n) (γ : ℕ → ℝ)
    (hγ : PrimalFeasible n γ) :
    ENNReal.ofReal (objective n γ) ≤ ospAdvNonneg n := by
  let Γ := (cyclicWeights n γ).map Complex.ofRealHom
  obtain ⟨hHerm, hreal, hdiag, hmask⟩ := cyclic_source_constraints n hn γ hγ.2
  have hnonneg (x y : Fin (2 * n)) : 0 ≤ (Γ x y).re :=
    cyclic_weights_nonneg_of_range hn γ hγ.1 x y
  unfold ospAdvNonneg
  exact cyclic_objective_le_witness_sup n hn γ
    (fun A => A.IsHermitian ∧ (∀ x y, (A x y).im = 0) ∧
      (∀ x y, x = y → A x y = 0) ∧ (∀ x y, 0 ≤ (A x y).re) ∧
      (∀ j, ‖A ⊙ ospDelta n j‖ ≤ 1))
    ⟨hHerm, hreal, hdiag, hnonneg, hmask⟩

/-- Every feasible point of the signed primal has objective at most the Public
unrestricted source adversary value. -/
theorem signed_primal_objective_le_osp_adv_neg (n : ℕ) (hn : 0 < n) (γ : ℕ → ℝ)
    (hγ : ‖toeplitz n γ‖ ≤ 1) :
    ENNReal.ofReal (objective n γ) ≤ ospAdvNeg n := by
  unfold ospAdvNeg sourceAdversary
  exact cyclic_objective_le_witness_sup n hn γ
    (fun A => A.IsHermitian ∧ (∀ x y, (A x y).im = 0) ∧
      (∀ x y, x = y → A x y = 0) ∧ (∀ j, ‖A ⊙ ospDelta n j‖ ≤ 1))
    (cyclic_source_constraints n hn γ hγ)

end Qatlib.Papers.AdversarySrch07.AdversarySdp
