/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.UniformTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A maximum principle relative to the true positive ground vector
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}

variable {f g : ℕ → ℝ}

/-- Difference between the two sides of the scaled three-term equation. -/
def defect (q n : ℕ) (s : ℝ) (x f : ℕ → ℝ) (i : ℕ) :=
  excess q n i s x*f i-neighborsAt n s i f

/-- The physical ground vector has zero defect everywhere. -/
theorem Mode.zero (h : Mode q n s x) (hi : i ≤ n) : defect q n s x x i = 0 :=
  sub_eq_zero.mpr (h.row hi)

private theorem ratio_max (h : Mode q n s x) (hi' : i < n)
    (hl : (f (i-1)-g (i-1))/x (i-1) ≤ (f i-g i)/x i)
    (hr : (f (i+1)-g (i+1))/x (i+1) ≤ (f i-g i)/x i) :
    defect q n s x g i ≤ defect q n s x f i := by
  have hp := h.pos hi'.le
  have h₁ := (div_le_div_iff₀ (h.pos (by omega : i-1 ≤ n)) hp).mp hl
  have h₂ := (div_le_div_iff₀ (h.pos hi') hp).mp hr
  apply le_of_mul_le_mul_right _ hp
  unfold defect neighborsAt
  linarith only [mul_le_mul_of_nonneg_left h₁ (prev_nonneg n i h.time.2.le),
    mul_le_mul_of_nonneg_left h₂ (next_nonneg n i h.time.2.le),
    congrArg (fun z => z*(f i-g i)) (h.row hi'.le)]

/-- Strict comparison on a bounded interval of lattice sites. Positivity of the true
eigenvector replaces any assumption of pointwise strict diagonal dominance. -/
theorem Mode.compare (h : Mode q n s x) (hj : j ≤ n)
    (hl : f i ≤ g i) (hr : f j ≤ g j)
    (hd : ∀ m, i < m → m < j → defect q n s x f m < defect q n s x g m)
    (hk : i ≤ k) (hk' : k ≤ j) : f k ≤ g k := by
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image (Finset.Icc i j)
    (fun m => (f m-g m)/x m) ⟨k,Finset.mem_Icc.mpr ⟨hk,hk'⟩⟩
  have hm' := Finset.mem_Icc.mp hm
  have he : f m ≤ g m := by
    rcases hm'.1.eq_or_lt with he|he
    · rwa [← he]
    rcases hm'.2.eq_or_lt with ht|ht
    · rwa [ht]
    exact ((hd m he ht).not_ge (ratio_max h (by omega)
      (hmax (m-1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))
      (hmax (m+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)))).elim
  have hmk := hmax k (Finset.mem_Icc.mpr ⟨hk,hk'⟩)
  have hh := hmk.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (h.pos (hm'.2.trans hj)).le)
  exact le_of_not_gt fun he => hh.not_gt (div_pos (sub_pos.mpr he) (h.pos (hk'.trans hj)))

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
