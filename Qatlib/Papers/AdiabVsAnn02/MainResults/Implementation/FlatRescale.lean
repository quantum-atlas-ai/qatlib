/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recovering the physical gap from the shifted chain

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
open scoped Classical
variable {n m k j w a b : ℕ} {s t x y z r E C ε : ℝ}
variable {v u : Fin (n+1) → ℝ}

namespace Profiles



/-- At a positive interpolation value determined by t the shifted operator
recovers the original matrix up to a scalar shift and positive scale. -/
theorem transfer (hn : 3 ≤ n) (ht : 0 ≤ t) :
    ∃ s ∈ Set.Ioc (0:ℝ) 1, split n s = s * gap n t := by
  let d : ℝ := Nat.choose (n-1) 2
  have hd : 0 < d := by unfold d; exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n-1)
  let s := d/(d+2*t)
  have hw : 0 < d+2*t := by positivity
  have hs : 0 < s := div_pos hd hw
  have he : (1-s)*d = s*(2*t) := by
    unfold s
    field_simp
    ring
  refine ⟨s,⟨hs,(div_le_one hw).mpr (by linarith)⟩,?_⟩
  refine affine_gap (hermitian n t) (physical n s)
    (c := s*t*n) hs.le (congrArg Matrix.charpoly ?_)
  ext i j
  simp only [path,spinH0,unitDriver,chain,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  change (1-s)*(d*((n:ℝ)/2*(1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i j-spinSx n i j))+_ = _
  rw [← mul_assoc (1-s) d,he]
  ring

/-- A single small gap in the shifted chain bounds the minimum of the actual path. -/
theorem minimum_le (hn : 3 ≤ n) (ht : 0 ≤ t) : minimum n ≤ gap n t := by
  obtain ⟨s,hs,he⟩ := transfer hn ht
  have hb : BddBelow (split n '' Set.Icc (0:ℝ) 1) := by
    refine ⟨0,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact (split_pos hn hu.2).le
  refine (csInf_le hb ⟨s,⟨hs.1.le,hs.2⟩,rfl⟩).trans ?_
  rw [he]
  exact mul_le_of_le_one_left (gap_pos (by omega) ht).le hs.2

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
