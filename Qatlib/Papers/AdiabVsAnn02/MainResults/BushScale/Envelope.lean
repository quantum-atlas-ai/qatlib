/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Apply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two disjoint localized trial vectors on the physical grid
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
variable {X Y : Shape} {x y₀ : Site n → ℝ}

/-- A quartic trial on the open integer interval around its center. -/
def envelope (j p i : ℕ) :=
  if i ∈ Set.Ioo (j-p) (j+p) then bump (rel j p i) else 0

/-- Envelope values are nonnegative. -/
theorem envelope_nonneg (j p i : ℕ) : 0 ≤ envelope j p i := by
  rw [envelope]
  split
  · exact sq_nonneg _
  exact le_rfl

/-- On the entire closed interval the polynomial is unchanged. -/
theorem envelope_eq (hp : 0 < p) (hl : p ≤ j) (hi : i ∈ Set.Icc (j-p) (j+p)) :
    envelope j p i = bump (rel j p i) := by
  have hh : (p:ℝ) ≠ 0 := by positivity
  by_cases ht : i ∈ Set.Ioo (j-p) (j+p)
  · exact ite_eq_left ht
  rw [envelope,ite_eq_right ht]
  have he : i = j-p ∨ i = j+p := by
    rw [Set.mem_Icc] at hi
    rw [Set.mem_Ioo] at ht
    omega
  rcases he with rfl|rfl
  · have hu : rel j p (j-p) = -1 := by rw [rel,Nat.cast_sub hl,div_eq_iff hh];ring
    rw [hu]
    norm_num [bump]
  have hu : rel j p (j+p) = 1 := by rw [rel,Nat.cast_add,div_eq_iff hh];ring
  rw [hu]
  norm_num [bump]

/-- The envelope at its center is strictly positive. -/
theorem envelope_center (hp : 0 < p) (hl : p ≤ j) : envelope j p j = 1 := by
  rw [envelope_eq hp hl ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩]
  simp [bump,rel]

/-- Trial vector in the sector with an ordinary-spin envelope. -/
def localized (n : ℕ) (s : ℝ) (j p : ℕ) := trial n s (envelope j p)

/-- A trial centered inside the grid cannot vanish identically. -/
theorem localized_ne (hs : s < 1) (hp : 0 < p) (hl : p ≤ j) (hj : j ≤ n) :
    localized n s j p ≠ 0 := by
  intro h
  have he := congrFun h (1,⟨j,by omega⟩)
  change axis n j s 1*envelope j p j = 0 at he
  rw [envelope_center hp hl,mul_one] at he
  exact (axis_pos n j hs 1).ne' he

/-- The two trials separated by two radii have disjoint nonzero supports. -/
theorem localized_orthogonal (n : ℕ) (s : ℝ) (h : j+p ≤ k-p) :
    localized n s j p ⬝ᵥ localized n s k p = 0 := by
  rw [dotProduct]
  apply sum_eq_zero
  intro z _
  unfold localized trial envelope
  by_cases hz : z.2.val ∈ Set.Ioo (j-p) (j+p)
  · have hd : z.2.val ∉ Set.Ioo (k-p) (k+p) :=
      fun he => (hz.2.trans_le h).not_ge he.1.le
    rw [ite_eq_right hd,mul_zero,mul_zero]
  rw [ite_eq_right hz,mul_zero,zero_mul]

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
