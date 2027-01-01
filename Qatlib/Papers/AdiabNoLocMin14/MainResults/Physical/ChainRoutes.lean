/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.CanonicalGap
public import Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical.ChainBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The canonical paths in either direction on a finite chain

Adiabatic optimization without local minima, after Jarret and Jordan,
arXiv:1405.7552v2.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.AdiabNoLocMin14.MainResults
open Qatlib.Papers.UnstrRandom10.MainResults Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {n : ℕ} {i j k z : Fin n} {ψ W : Fin n → ℝ} {a E : ℝ}

namespace Segment

open SimpleGraph Canonical

/-- Realization of the interval starting at the smaller index, without any repeated site. -/
theorem forward (i j : Fin n) (h : i ≤ j) :
    ∃ p : (pathGraph n).Walk i j, p.IsPath ∧ p.length = j.val-i.val ∧
      ∀ k ∈ p.support, i ≤ k ∧ k ≤ j := by
  obtain rfl | h := h.eq_or_lt
  · exact ⟨.nil,by simp,by simp,by simp⟩
  let u : Fin n := ⟨i.val+1,by omega⟩
  have hu : i < u := Fin.lt_def.mpr (Nat.lt_succ_self _)
  have hv : u ≤ j := Fin.le_def.mpr (show i.val+1 ≤ j.val from h)
  have e : (pathGraph n).Adj i u := pathGraph_adj_of_val_succ rfl
  obtain ⟨p,hp,hl,hs⟩ := forward u j hv
  refine ⟨.cons e p,?_,?_,?_⟩
  · rw [Walk.isPath_def,Walk.support_cons,List.nodup_cons]
    exact ⟨fun hi => hu.not_ge (hs _ hi).1,hp.support_nodup⟩
  · rw [Walk.length_cons,hl]
    dsimp only [u]
    omega
  · intro k hk
    rw [Walk.support_cons,List.mem_cons] at hk
    rcases hk with rfl|hk
    · exact ⟨le_rfl,h.le⟩
    · exact ⟨hu.le.trans (hs k hk).1,(hs k hk).2⟩
termination_by j.val-i.val
decreasing_by omega

/-- Absolute distance in vertex indices. -/
def length (i j : Fin n) := (j.val-i.val)+(i.val-j.val)

/-- Every canonical path lies between its endpoints and has the printed length. -/
theorem exists_segment (i j : Fin n) :
    ∃ p : (pathGraph n).Walk i j, p.IsPath ∧ p.length = length i j ∧
      ∀ k ∈ p.support, (i ≤ k ∧ k ≤ j) ∨ (j ≤ k ∧ k ≤ i) := by
  rcases le_total i j with h|h
  · obtain ⟨p,hp,hl,hs⟩ := forward i j h
    exact ⟨p,hp,by rw [hl,length,Nat.sub_eq_zero_of_le h,add_zero],fun k hk => .inl (hs k hk)⟩
  · obtain ⟨p,hp,hl,hs⟩ := forward j i h
    refine ⟨p.reverse,p.isPath_reverse_iff.mpr hp,?_,?_⟩
    · rw [Walk.length_reverse,hl,length,Nat.sub_eq_zero_of_le h,zero_add]
    · intro k hk
      rw [Walk.support_reverse,List.mem_reverse] at hk
      exact .inr (hs k hk)

/-- Section 5.2's family Γ, on all ordered pairs. -/
def routes (n : ℕ) : Routes (pathGraph n) where
  go i j := (exists_segment i j).choose
  trail i j := (exists_segment i j).choose_spec.1.isTrail
  same i := by
    apply Walk.eq_nil_iff_nil.mpr
    apply Walk.length_eq_zero_iff.mp
    rw [(exists_segment i i).choose_spec.2.1]
    simp [length]

/-- No superlevel walk on a path can skip an intervening site. -/
theorem crossing (p : (pathGraph n).Walk i j) (h : ∀ t ∈ p.support, a ≤ ψ t)
    (hk : (i ≤ k ∧ k ≤ j) ∨ (j ≤ k ∧ k ≤ i)) : a ≤ ψ k := by
  induction p with
  | nil =>
    rename_i x
    have he : k = x := by omega
    exact h _ (by simp [he])
  | @cons x y z ha p ih =>
    by_cases he : k = x
    · exact h _ (by simp [he])
    rw [SimpleGraph.pathGraph_adj] at ha
    exact ih (fun t ht => h t (by simp [ht])) (by omega)

/-- On the closed interval, every amplitude dominates the smaller endpoint.
The endpoint j itself must be included. -/
theorem min_endpoint (hs : IsSinglePeaked (pathGraph n) ψ)
    (hk : (i ≤ k ∧ k ≤ j) ∨ (j ≤ k ∧ k ≤ i)) : min (ψ i) (ψ j) ≤ ψ k := by
  let _ : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨r,hr⟩ := has_peak (pathGraph n) ψ
  obtain ⟨p,hp⟩ := reach_peak hs hr i
  obtain ⟨q,hq⟩ := reach_peak hs hr j
  by_cases h : (i ≤ k ∧ k ≤ r) ∨ (r ≤ k ∧ k ≤ i)
  · exact min_le_of_left_le (crossing p hp h)
  · exact min_le_of_right_le (crossing q hq (by omega))

end Segment

end Qatlib.Papers.AdiabNoLocMin14.MainResults.Physical
