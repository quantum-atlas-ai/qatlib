/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule.Mirrored
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Off-diagonal commutators vanish within a layer of disjoint pairs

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

/-- A disjoint matching permits the cross terms of the two sums to be dropped. -/
theorem matching_identity (op : τ → Matrix (Fin D) (Fin D) ℂ)
    (h : ps.Pairwise (fun p q => Commute (op p.1) (op q.2) ∧
      Commute (op q.1) (op p.2))) :
    pfComm (ps.map fun p => op p.1).sum (ps.map fun p => op p.2).sum =
      (ps.map (value op)).sum := by
  induction ps with
  | nil => simp [pfComm]
  | cons z ps ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp h
    have aux (l : List (τ × τ))
        (hl : ∀ p ∈ l, Commute (op z.1) (op p.2) ∧ Commute (op p.1) (op z.2)) :
        Commute (op z.1) (l.map fun p => op p.2).sum ∧
        Commute (l.map fun p => op p.1).sum (op z.2) := by
      induction l with
      | nil => exact ⟨Commute.zero_right _, Commute.zero_left _⟩
      | cons p l ih' =>
        obtain ⟨ha, hb⟩ := hl p List.mem_cons_self
        obtain ⟨hc, hd⟩ := ih' (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        exact ⟨ha.add_right hc, hb.add_left hd⟩
    obtain ⟨ha, hb⟩ := aux ps hh
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      List.sum_cons, ← ih ht]
    simp only [value, pfComm, add_mul, mul_add, ha.eq, hb.eq]
    abel

/-- Pairwise disjoint union supports supply both required commutations. -/
theorem cross_commutes (h : Supported op sites us)
    (hs : ∀ z ∈ ps, z.1 ∈ us ∧ z.2 ∈ us)
    (hd : ps.Pairwise (fun p q => Disjoint (footprint sites p) (footprint sites q))) :
    ps.Pairwise (fun p q => Commute (op p.1) (op q.2) ∧ Commute (op q.1) (op p.2)) := by
  apply List.Pairwise.imp_of_mem _ hd
  intro p q hp hq hh
  have h₁ : Disjoint (sites p.1) (sites q.2) :=
    Disjoint.mono Finset.subset_union_left Finset.subset_union_right hh
  have h₂ : Disjoint (sites q.1) (sites p.2) :=
    Disjoint.mono Finset.subset_union_left Finset.subset_union_right hh.symm
  exact ⟨h.2 _ (hs p hp).1 _ (hs q hq).2 h₁, h.2 _ (hs q hq).1 _ (hs p hp).2 h₂⟩

/-- A whole matching executes in four rows with zero sum and the exact signed correction. -/
theorem block_spec (h : Supported op sites us)
    (hs : ∀ z ∈ ps, z.1 ∈ us ∧ z.2 ∈ us)
    (hd : ps.Pairwise (fun p q => Disjoint (footprint sites p) (footprint sites q))) :
    (labelledLayers (pulse op) (block ps)).sum = 0 ∧
      leading (labelledLayers (pulse op) (block ps)) = (ps.map (value op)).sum := by
  rw [block_terms]
  constructor
  · simp only [List.sum_cons, List.sum_nil]
    abel
  rw [loop_leading, ← add_smul, show (1/2:ℝ) + 1/2 = 1 by norm_num, one_smul]
  exact matching_identity op (cross_commutes h hs hd)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Reschedule
