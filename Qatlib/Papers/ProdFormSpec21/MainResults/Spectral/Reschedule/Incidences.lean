/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.EdgeBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Parallel matchings on pair supports

We use the ordered product convention in Eq. (1) of [ProdFormSpec21].
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace

variable {D N k d w m n L : ℕ} {τ υ : Type*}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {xs ys zs : List (Matrix (Fin D) (Fin D) ℂ)}
variable {op : τ → Matrix (Fin D) (Fin D) ℂ} {sites : τ → Finset (Fin N)}
variable {us vs : List τ} {gs hs : List (List τ)}
variable {ps : List (τ × τ)} {bs : List (List (τ × τ))}
variable {t ε gap δ J C : ℝ}

/-- Real-valued site indicator used in the charge estimate. -/
def hit (sites : τ → Finset (Fin N)) (j : Fin N) (a : τ) : ℝ :=
  if j ∈ sites a then 1 else 0

/-- The sum of the real indicators is the site incidence. -/
theorem hit_total (sites : τ → Finset (Fin N)) (j : Fin N) (us : List τ) :
    (us.map (hit sites j)).sum = incidence sites j us := by
  induction us with
  | nil => simp [incidence]
  | cons a us ih =>
    rw [List.map_cons, List.sum_cons, ih, incidence]
    by_cases h : j ∈ sites a <;> simp [hit, h]

/-- A pair uses each site in its union at most once. -/
theorem union_hit (sites : τ → Finset (Fin N)) (j : Fin N) (z : τ × τ) :
    hit (footprint sites) j z ≤ hit sites j z.1 + hit sites j z.2 := by
  by_cases ha : j ∈ sites z.1 <;> by_cases hb : j ∈ sites z.2 <;>
    norm_num [hit, footprint, ha, hb]

/-- Each site participates in at most kd² correction pairs. -/
theorem pair_incidence (hk : ∀ a ∈ gs.flatten, (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j gs.flatten ≤ d) (j : Fin N) :
    incidence (footprint sites) j (edges sites gs) ≤ k*d*d := by
  have hf : ∀ a, 0 ≤ hit sites j a := by
    intro a
    unfold hit
    split <;> norm_num
  have h := (List.sum_le_sum (l := edges sites gs) (fun z _ => union_hit sites j z)).trans
    (edges_bound hf hk hd)
  rw [hit_total, hit_total] at h
  have hx : (incidence sites j gs.flatten:ℝ) ≤ d := by exact_mod_cast hd j
  have h' := h.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  exact_mod_cast h'

/-- Disjoint pair rounds exist at the same control width as a pass through the terms. -/
theorem pair_rounds (hn : 0 < N)
    (ha : ∀ a ∈ gs.flatten, (sites a).Nonempty ∧ (sites a).card ≤ k)
    (hd : ∀ j, incidence sites j gs.flatten ≤ d) :
    ∃ bs, DisjointGroups (footprint sites) (slotCount N) bs ∧
      bs.flatten.Perm (edges sites gs) ∧
      (bs.length:ℝ) ≤ (↑(2*k) + 2:ℝ)*(↑(k*d*d))*Real.sqrt N := by
  have hs : ∀ z ∈ edges sites gs,
      (footprint sites z).Nonempty ∧ (footprint sites z).card ≤ 2*k := by
    intro z hz
    obtain ⟨u, v⟩ := endpoints hz
    obtain ⟨j, hj⟩ := (ha z.1 u).1
    refine ⟨⟨j, Finset.mem_union.mpr (.inl hj)⟩, ?_⟩
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (ha z.1 u).2 (ha z.2 v).2)
  obtain ⟨bs, hb, hp, _, hh⟩ := assignment_counts hn hs
    (pair_incidence (fun a hx => (ha a hx).2) hd)
  exact ⟨bs, hb, hp, hh⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
