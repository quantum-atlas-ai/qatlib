/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Mass.Laws

@[expose] public section

/-!
# The two count laws for coherent preparation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Mass

open Polynomial
open Matrix
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
open Qatlib.Concepts.BlockEncoding.EncodingCore

variable {A I J : Type} {D r h k l m q : ℕ}

variable [Fintype A] [DecidableEq A] [DecidableEq J] (R : Rows D J A) (z : J × A)


variable [Fintype J]

/-- Total squared row mass for a given jump count. -/
theorem jumps (hz : R.coeff z.1 z.2 = 1) (r : ℕ) (hk : k ≤ h) :
    (∑ j : Small z.1 r h, if count z.1 j.val = k then
      (compressed R z r h).mass j ^ 2 else 0) =
      (r.choose k:ℝ) * activity R z ^ k * freeMass (drift R z) (r-k) (h-k) ^ 2 := by
  let g := fun l => if l = k then freeMass (drift R z) (r-k) (h-k) ^ 2 else 0
  have he := counted z.1 (fun j => forced R z j ^ 2) (by simp [forced]) r h g
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))] at he
  · simp only [g,ite_true] at he
    rw [activity,←he]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : count z.1 j.val = k
    · rw [mass R z hz,mul_pow,←Finset.prod_pow,hj]
      simp
    · simp [hj]
  · intro l _ hne
    simp [g,hne]

/-- Before normalizing a fixed row, exactly d additional occupied sites
have the following weight. The expression is valid even in an empty row. -/
theorem extras (hz : R.coeff z.1 z.2 = 1) (j : Small z.1 r h)
    (hd : count z.1 j.val + k ≤ h) :
    (∑ a : Small z r h, if count z a.val = count z.1 j.val + k then
      ‖(compressed R z r h).coeff j a‖ else 0) =
      (∏ i, forced R z (j.val i)) *
        (((r-count z.1 j.val).choose k : ℝ) * drift R z ^ k) := by
  let l := count z.1 j.val + k
  let f := fun a : Fin r → J × A => if count z a = l then ‖scalar R a‖ else 0
  change (∑ a : Small z r h, if count z a.val = l then ‖component R j.val a.val‖ else 0) = _
  rw [sum_small (n:=r) z h (fun a => if count z a = l then ‖component R j.val a‖ else 0)]
  calc
    _ = ∑ a, (if labels a = j.val then f a else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hl : count z a = l
      · have hle : l ≤ h := hd
        by_cases ha : labels a = j.val <;> simp [component,f,ha,hl,hle]
      · simp [hl,f]
    _ = ∑ a : Fin r → A, f (zip j.val a) := sum_address _ _
    _ = layer R z j.val l := by simp [layer,f,Truncation.scalar,Truncation.zip,norm_prod]
    _ = _ := by rw [layer_formula R z hz]; simp [l]

end Qatlib.Papers.LindbladSim16.MainResults.Mass
