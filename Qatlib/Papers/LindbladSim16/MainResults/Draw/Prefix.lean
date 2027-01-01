/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Read

@[expose] public section

/-!
# Inactive independent slots integrate to one
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Draw

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small vacant support support_card count_support)

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] {z : X} {p : Fin k → Fin r × X}

/-- Restrict a fixed-size register to its active slots. -/
def active (hk : k ≤ h) (a : Fin h → Y) : Fin k → Y := fun j => a (j.castLE hk)

/-- Integrating out the inactive suffix for a product of arbitrary
site-dependent distributions. -/
theorem active_sum [Fintype Y] (hk : k ≤ h) (v : Fin h → Y → ℝ) (hv : ∀ i, ∑ a, v i a = 1)
    (g : (Fin k → Y) → ℝ) :
    (∑ a : Fin h → Y, (∏ i, v i (a i)) * g (active hk a)) =
      ∑ a : Fin k → Y, (∏ i, v (i.castLE hk) (a i)) * g a := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [←(Fin.appendEquiv (α:=Y) k l).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hp (b : Fin l → Y) : active hk (Fin.append a b) = a :=
    funext fun i => Fin.append_left _ _ _
  change (∑ b : Fin l → Y, (∏ i, v i (Fin.append a b i)) * g (active hk (Fin.append a b))) = _
  simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,hp,←Finset.sum_mul,
    ←Finset.mul_sum]
  have he := Fintype.prod_sum (fun i : Fin l => v (i.natAdd k))
  rw [←he]
  simp only [hv,Finset.prod_const_one,mul_one]
  rfl

theorem active_iid [Fintype Y] (hk : k ≤ h) (v : Y → ℝ) (hv : ∑ a, v a = 1)
    (g : (Fin k → Y) → ℝ) :
    (∑ a : Fin h → Y, (∏ i, v (a i)) * g (active hk a)) =
      ∑ a : Fin k → Y, (∏ i, v (a i)) * g a :=
  active_sum hk (fun _ => v) (fun _ => hv) g

end Qatlib.Papers.LindbladSim16.MainResults.Draw
