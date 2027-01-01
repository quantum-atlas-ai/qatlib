/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Area
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Trial vector with a sign change at an arbitrary physical edge
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}

/-- Change signs strictly after edge k. This boundary moves independently of
the auxiliary probability-balancing cut. -/
def signed (k : ℕ) (v : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
  if i.val ≤ k then v i else -v i

/-- The trial vector keeps the original distribution. -/
theorem signed_sq (k : ℕ) (v : Fin (n+1) → ℝ) (i) : (signed k v i)^2 = (v i)^2 := by
  unfold signed
  split <;> simp

private theorem kinetic_difference (v : Fin (n+1) → ℝ) (k : Fin n) :
    mean v (spinSx n)-mean (signed k.val v) (spinSx n) =
      2*edge n k.val*v k.castSucc*v k.succ := by
  rw [Inertia.transverse,Inertia.transverse,← sum_sub_distrib,sum_eq_single_of_mem k (mem_univ _)]
  · simp only [signed,Fin.val_castSucc,Fin.val_succ,le_refl,ite_true,
      Nat.not_succ_le_self,ite_false]
    ring
  · intro i _ hi
    have he : i.val ≠ k.val := fun h => hi (Fin.ext h)
    rcases lt_or_gt_of_ne he with h|h
    · simp only [signed,Fin.val_castSucc,Fin.val_succ,ite_eq_left h.le,ite_eq_left
        (show i.val+1 ≤ k.val from h),sub_self]
    simp only [signed,Fin.val_castSucc,Fin.val_succ,ite_eq_right h.not_ge,ite_eq_right
      (show ¬i.val+1 ≤ k.val by omega)]
    ring

/-- The actual physical energy increment has support on exactly one edge. -/
theorem signed_difference (q : ℕ) (s : ℝ) (v : Fin (n+1) → ℝ) (k : Fin n) :
    mean (signed k.val v) (symH q n s)-mean v (symH q n s) =
      4*hopping n k.val s*(v k.castSucc*v k.succ) := by
  simp only [symH,spinH0,mean_add,mean_smul,Inertia.driver,Inertia.mass,symHP,mean_diag,signed_sq]
  unfold hopping
  linarith only [congrArg (fun z => (1-s)*(Nat.choose (n-1) 2:ℝ)*z) (kinetic_difference v k)]

/-- A pair of sites on opposite sides gives a quantitative overlap deficit. -/
theorem signed_deficit (v : Fin (n+1) → ℝ) (hv : ∑ i, (v i)^2 = 1)
    (k : ℕ) (i j : Fin (n+1)) (hi : i.val ≤ k) (hj : k < j.val) :
    2*(v i*v j)^2 ≤ 1-(v ⬝ᵥ signed k v)^2 := by
  have hh := minor_bound hv (v := signed k v) (by simp only [signed_sq,hv]) i j
  rw [show signed k v i = v i by rw [signed,ite_eq_left hi],
    show signed k v j = -v j by rw [signed,ite_eq_right hj.not_ge]] at hh
  linarith only [hh]

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
