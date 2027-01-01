/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.SK.Coordinates
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Eliminating the twofold center degeneracy

Include the center itself to obtain an honest bijection in both
directions. Forgetting it accounts for the factor of two in the
change of measure.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.SK

open Definitions Message

variable {p : ℕ}


theorem coordinates_injective :
    Function.Injective (fun a : Bits p => (hat a,a (middle p))) := by
  apply ((Fintype.bijective_iff_surjective_and_card _).mpr _).injective
  constructor
  · rintro ⟨u,b⟩
    exact ⟨restore u b,restored u b⟩
  · simp [Bits,Edges,pow_add,two_mul]

theorem restore_hat (a : Bits p) : restore (hat a) (a (middle p)) = a :=
  coordinates_injective (restored _ _)

/-- Recover each spin up to the common center sign. -/
theorem path_hat (a : Bits p) (j : Pos p) : path (hat a) j = (a j ^^ a (middle p)) := by
  have h := congrFun (restore_hat a) j
  change (path (hat a) j ^^ a (middle p)) = a j at h
  rw [← h]
  simp

/-- The map from Eq. (6.7) remembers the free center spin. -/
def coordinates (p : ℕ) : Bits p ≃ Edges p × Bool where
  toFun a := (hat a,a (middle p))
  invFun u := restore u.1 u.2
  left_inv := restore_hat
  right_inv u := restored u.1 u.2

theorem sum_edges (g : Edges p → ℂ) : ∑ a, g (hat a) = 2 * ∑ u, g u := by
  have h := (coordinates p).sum_comp (fun v => g v.1)
  refine h.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Finset.sum_add_distrib,two_mul]

theorem H_hat (β γ : Fin p → ℝ) (m : ℕ) (a : Bits p) :
    H β γ m (path (hat a)) = H β γ m a := by
  have h : path (hat a) = fun j => a j ^^ a (middle p) := funext (path_hat a)
  rw [h]
  cases a (middle p) <;> simp [H_neg]

/-- Any summand constant on the two center choices can be reduced to
the canonical representative with center +1. -/
theorem sum_path (g : Bits p → ℂ) (h : ∀ a, g (fun j => !(a j)) = g a) :
    ∑ a, g a = 2 * ∑ u, g (path u) := by
  rw [← sum_edges (fun u => g (path u))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show path (hat a) = fun j => a j ^^ a (middle p) from funext (path_hat a)]
  cases a (middle p) <;> simp [h]

end Qatlib.Papers.QAOADepthCut22.MainResults.SK
