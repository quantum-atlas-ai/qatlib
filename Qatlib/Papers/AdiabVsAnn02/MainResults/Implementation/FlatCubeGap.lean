/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FlatCube
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Ground-state simplicity on the full Boolean cube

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

open Annealing WeightSector

/-- A statement true at zero and preserved under every bit flip holds everywhere. -/
theorem reach (P : Bits n → Prop) (hp : P (fun _ => false))
    (hf : ∀ z i, P z → P (Annealing.flip i z)) (z : Bits n) : P z := by
  have step (k : ℕ) : ∀ w : Bits n, hammingWeight w ≤ k → P w := by
    induction k with
    | zero =>
      intro w hw
      rwa [(weight_zero w).mp (Nat.eq_zero_of_le_zero hw)]
    | succ k ih =>
      intro w hw
      by_cases h : ∃ i, w i = true
      · obtain ⟨i,hi⟩ := h
        have hh := flip_weight i w
        simp [hi,bitToNat] at hh
        have ha := ih (Annealing.flip i w) (by omega)
        simpa only [flip_twice] using hf _ i ha
      have he : w = (fun _ => false) := by
        funext i
        cases e : w i
        · rfl
        exact (h ⟨i,e⟩).elim
      rwa [he]
  exact step _ z le_rfl

/-- All bit strings have positive excitation cost at the endpoint except
the unique optimum. The connected graph handles the rest of the time interval. -/
theorem cube_pos (hn : 3 ≤ n) (hs : s ≤ 1) : 0 < cube_split n s := by
  have hc := enough (show 0 < n by omega)
  rcases hs.eq_or_lt with e|hs
  · subst s
    refine diagonal_positive (cube_self n 1) hc
      (fun z => cost n (hammingWeight z)) (by simp [cube,full,diagonalCost]) (fun _ => false) ?_
    intro z hz
    rw [(weight_zero _).mpr rfl,cost_zero]
    exact zero_lt_one.trans_le (optimum (by omega)
      (Nat.pos_of_ne_zero fun h => hz ((weight_zero _).mp h)))
  apply gap_of_index (cube_self n s) hc (fun _ => false)
  intro u hu x he hx
  funext z
  apply reach (fun w => x w = 0) hx _ z
  exact fun w i hw => propagate (cube_self n s) (cube_off hn hs) hu he hw (cube_edge hn hs w i)

/-- Continuity here is for the actual ordered levels, regardless of degeneracies
above the ground. -/
theorem cube_continuous (n : ℕ) : Continuous (cube_split n) := by
  apply continuous_gap (cube_self n)
  intro i j
  simp only [cube,full,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

/-- Positivity survives minimization separately at every finite size. -/
theorem cube_min_pos (hn : 3 ≤ n) : 0 < cube_min n := by
  obtain ⟨s,hs,he⟩ := attains (cube_continuous n)
  rw [cube_min,← he]
  exact cube_pos hn hs.2

end Profiles

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
