/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Ordinary.Area

@[expose] public section

/-!
# Only the small input alphabets and count require dense synthesis
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Ordinary

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Label)
open Qatlib.Papers.LindbladSim16.MainResults.Native
  (width width_bound denseCost binary_size space_eq)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline (level)
open Qatlib.Papers.LindbladSim16.MainResults.Bitonic (ports)

variable {m q b h k u a n : ℕ}

/-- One uniform polynomial for dense gates on any joint letter and
at most one additional control or data qubit. -/
def table (a : ℕ) := 768*(a+2)^3 * (128*(a+1)^2)^2

/-- Coefficient of the quadratic count-table cost. -/
def count (u : ℕ) := 768*(u+4)^3 * 32^2

theorem dense (hw : k+1 ≤ n) (hp : 2^k ≤ a) :
    denseCost k ≤ 768*n^3 * a^2 := by
  rw [denseCost,show 4^k = (2^k)^2 by rw [←pow_mul,mul_comm,pow_mul]; rfl]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _))
    (Nat.pow_le_pow_left hp _)

theorem letter_dimension (m q : ℕ) :
    2^(Meters.size m q+1) ≤ 128*(letters m q+1)^2 := by
  let j := Fintype.card (Option (Fin m))
  let a := Fintype.card (Label m q)
  have hs : j+a+4 = letters m q := by
    simp only [j,a,Fintype.card_option,Fintype.card_fin,Decomposition.label_count,letters]
  have hv : 8*(j+1) ≤ 8*(letters m q+1) := by omega
  have hw : 8*(a+1) ≤ 8*(letters m q+1) := by omega
  rw [Meters.size,pow_succ,pow_add]
  refine (Nat.mul_le_mul_right 2 (Nat.mul_le_mul ((binary_size j).trans hv)
    ((binary_size a).trans hw))).trans_eq ?_
  ring

theorem letter_cost (hk : k ≤ Meters.size m q+1) :
    denseCost k ≤ table (letters m q) :=
  dense (show k+1 ≤ letters m q+2 by have := alphabet m q; omega)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans (letter_dimension m q))

theorem count_cost (hu : level h ≤ u) (hk : k ≤ width (h+1)+1) (b : ℕ) :
    denseCost k ≤ area b h * count u := by
  have he := (count_level h).trans hu
  have hw : k+1 ≤ u+4 := by rw [width] at hk; omega
  have hp : 2^k ≤ 32*(h+1) := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans ?_
    rw [pow_succ]
    have hh := binary_size (h+1)
    omega
  refine (dense hw hp).trans ?_
  rw [mul_pow,count]
  exact (show 768*(u+4)^3*(32^2*(h+1)^2) = (h+1)^2*(768*(u+4)^3*32^2) by ring).trans_le
    (Nat.mul_le_mul_right _ (area_low b h).2.2.1)

end Qatlib.Papers.LindbladSim16.MainResults.Ordinary
