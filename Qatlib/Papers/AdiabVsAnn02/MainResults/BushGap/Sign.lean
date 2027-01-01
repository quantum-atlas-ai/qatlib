/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap.Endpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Changing sign on both chains across the same cut

Since both components at each layer change sign together, the root
interaction has identical energy. The entire energy excess comes from
two ordinary-bit edges in the unscaled matrix.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap

open Matrix Coherent Tunneling Finset
variable {n : ℕ} {d s E : ℝ}

/-- Reflect the signs at weights strictly above k. -/
def turn (k : ℕ) (v : Site n → ℝ) (z : Site n) :=
  if z.2.val ≤ k then v z else -v z

/-- The transformation leaves all probabilities unchanged. -/
theorem turn_sq (k : ℕ) (v : Site n → ℝ) (z : Site n) :
    (turn k v z)^2 = (v z)^2 := by
  unfold turn
  split <;> simp

/-- On a balanced vector this sign change gives an orthogonal competitor. -/
theorem turn_dot (k : ℕ) (v : Site n → ℝ) : v ⬝ᵥ turn k v = diff k v := by
  rw [dotProduct,diff]
  refine sum_congr rfl fun z _ => ?_
  unfold turn
  split <;> ring

private theorem spin_change (k : Fin n) (v : Site n → ℝ) (a : Fin 2) :
    mean (branch v a) (spinSx n) - mean (branch (turn k.val v) a) (spinSx n) =
      2*edge n k.val * v (a,k.castSucc) * v (a,k.succ) := by
  rw [Inertia.transverse,Inertia.transverse,← sum_sub_distrib,sum_eq_single_of_mem k (mem_univ _)]
  · simp [branch,turn]
    ring
  · intro i _ hi
    have h₀ : i.val ≠ k.val := fun he => hi (Fin.ext he)
    rcases h₀.lt_or_gt with h|h
    · simp [branch,turn,h.le,h]
    · simp [branch,turn,not_le.mpr h,show ¬i.val < k.val by omega]

private theorem leaf_change (k : Fin n) (v : Site n → ℝ) (a : Fin 2) :
    mean (branch (turn k.val v) a) (unitDriver n) - mean (branch v a) (unitDriver n) =
      2*edge n k.val * v (a,k.castSucc) * v (a,k.succ) := by
  have he : Inertia.mass (branch (turn k.val v) a) = Inertia.mass (branch v a) :=
    sum_congr rfl (fun i _ => turn_sq k.val v (a,i))
  rw [Inertia.driver,Inertia.driver,he]
  linarith only [spin_change k v a]

private theorem root_same (k : ℕ) (v : Site n → ℝ) :
    (∑ i, (turn k v (0,i)-turn k v (1,i))^2) = ∑ i, (v (0,i)-v (1,i))^2 := by
  refine sum_congr rfl fun i _ => ?_
  simp only [turn]
  split <;> ring

/-- Exact energy difference, with both crossing bonds. -/
theorem turn_energy (k : Fin n) (v : Site n → ℝ) (d s : ℝ) :
    mean (turn k.val v) (bushHLam n d s) - mean v (bushHLam n d s) =
      2*(1-s)*edge n k.val *
        (v (0,k.castSucc)*v (0,k.succ) + v (1,k.castSucc)*v (1,k.succ)) := by
  simp only [bushHLam,mean_add,mean_smul,driver_mean,cost_mean,turn_sq,root_same]
  linarith only [congrArg (fun x => (1-s)*x) (leaf_change k v 0),
    congrArg (fun x => (1-s)*x) (leaf_change k v 1)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushGap
