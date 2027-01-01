/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Ternary.Chain
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Eliminating a pair by its half-difference

The aligned pair induces no field. Each of the other two choices
multiplies the local factors on all earlier pairs. This is an exact
identity of sums and requires no positivity assumption.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Ternary

namespace Chain

variable (L : Chain) (t : ℕ) (d : Option Bool)

/-- A later pair of difference d changes only the local fields. -/
def shift : Chain :=
  { L with single := fun i x => L.single i x * L.edge i t x d }

/-- Apply one mixer, then the site's diagonal and external fields. -/
def next (B : Site → ℂ) (x : Site) :=
  L.single t x * ∑ y, mix (L.angle t) x y * B y

/-- Separate the three possible differences. -/
def part (d : Option Bool) (B : Site → ℂ) (x : Site) :=
  if key x = d then B x else 0

theorem shift_none : L.shift t none = L := by
  simp [shift,edge]

theorem path_shift (x : Fin (t+1) → Site) :
    (L.shift t d).path t x = L.path t x * L.links t x d := by
  rw [path,path,links,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [shift]
  have he : (L.shift t d).edge = L.edge := rfl
  simp only [shift] at he
  rw [he]
  ring

theorem sum_succ (B : Site → ℂ) :
    L.sum (t+1) B = ∑ x : Fin (t+1) → Site,
      L.path t x * L.links t x (key (x (Fin.last t))) * L.next t B (x (Fin.last t)) := by
  rw [sum,sum_append]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [next,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [path_append,append_last]
  ring

/-- The two diagonal paths have the same induced field. The recursion
therefore has exactly three children per internal node. -/
theorem split (B : Site → ℂ) :
    L.sum (t+1) B = L.sum t (part none (L.next t B)) +
      (L.shift t (some false)).sum t (part (some false) (L.next t B)) +
      (L.shift t (some true)).sum t (part (some true) (L.next t B)) := by
  rw [sum_succ,sum,sum,sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [path_shift,path_shift]
  rcases h : key (x (Fin.last t)) with _ | (_|_) <;> simp [part,h,links,edge]

end Chain

end Qatlib.Papers.QAOADepthCut22.MainResults.Ternary
