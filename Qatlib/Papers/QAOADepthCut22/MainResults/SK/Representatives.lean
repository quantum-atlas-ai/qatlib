/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.SK.Signs

@[expose] public section

/-!
# An explicit bipartition of the asymmetric words

Choose the representative whose first restored spin is positive.
For positive level this spin always changes under bar.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.SK

open Definitions Message

variable {p : ℕ}


def lead (u : Edges p) := path u ⟨0,by omega⟩

theorem lead_bar {u : Edges p} (h : level u ≠ 0) : lead (bar u) = !(lead u) := by
  have hp : 0 < p := (Nat.pos_of_ne_zero h).trans_le (depth_bound (path u))
  let r : Fin p := ⟨0,hp⟩
  change path (bar u) (left r) = !(path u (left r))
  rw [path_bar,prime_left,ite_eq_left (show r.val < T (path u) from Nat.pos_of_ne_zero h)]

def asymmetric (p : ℕ) := Finset.univ.filter (fun u : Edges p => level u ≠ 0)

/-- A concrete set D as in the paragraph before Eq. (6.27). -/
def representatives (p : ℕ) := (asymmetric p).filter (fun u => lead u = false)

theorem asymmetric_iff (u : Edges p) : u ∈ asymmetric p ↔ level u ≠ 0 := by
  simp only [asymmetric,Finset.mem_filter,Finset.mem_univ,true_and]

theorem represents (u : Edges p) : u ∈ representatives p ↔ level u ≠ 0 ∧ lead u = false := by
  rw [representatives,Finset.mem_filter,asymmetric_iff]

theorem exactly_one {u : Edges p} (h : level u ≠ 0) :
    bar u ∈ representatives p ↔ u ∉ representatives p := by
  simp only [represents,level_bar,h,ne_eq,not_false_eq_true,true_and,lead_bar h]
  cases lead u <;> simp

theorem sum_pairs (g : Edges p → ℂ) :
    ∑ u ∈ asymmetric p, g u =
      ∑ v ∈ representatives p, (g v + g (bar v)) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun v => lead v = false),Finset.sum_add_distrib]
  congr 1
  symm
  refine Finset.sum_bij (fun v _ => bar v) ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hl,hv'⟩ := (represents _).mp hv
    simp only [Finset.mem_filter,asymmetric_iff,level_bar,lead_bar hl,hv']
    exact ⟨hl,by decide⟩
  · intro u _ v _ h
    simpa only [bar_twice] using congrArg bar h
  · intro u hu
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hu
    have h := (asymmetric_iff _).mp ha
    exact ⟨bar u,(exactly_one h).mpr fun hv => hb ((represents _).mp hv).2,bar_twice u⟩
  · exact fun _ _ => rfl

end Qatlib.Papers.QAOADepthCut22.MainResults.SK
