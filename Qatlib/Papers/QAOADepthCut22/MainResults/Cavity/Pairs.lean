/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Cavity.Partition
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Indexing independent couplings once per unordered pair

Each pair is stored with the lower index first. Isolate vertex zero,
then either endpoint of the marked edge, without introducing loops or
duplicating independent variables.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Cavity


variable {n : ℕ}

/-- The indices j < k of the complete-graph Hamiltonian. -/
abbrev Bond (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

/-- Every edge incident with the first vertex. -/
def incident (j : Fin n) : Bond (n+1) :=
  ⟨(0,j.succ),Fin.succ_pos _⟩

/-- An edge disjoint from the first vertex. -/
def skip (e : Bond n) : Bond (n+1) :=
  ⟨(e.val.1.succ,e.val.2.succ),Fin.succ_lt_succ_iff.mpr e.property⟩

private theorem incident_inj : Function.Injective (incident (n := n)) := by
  intro i j h
  exact Fin.succ_injective n (congrArg (fun e : Bond (n+1) => e.val.2) h)

private theorem skip_inj : Function.Injective (skip (n := n)) := by
  intro x y h
  apply Subtype.ext
  exact Prod.ext (Fin.succ_injective n (congrArg (fun e : Bond (n+1) => e.val.1) h))
    (Fin.succ_injective n (congrArg (fun e : Bond (n+1) => e.val.2) h))

theorem incident_ne_skip (j : Fin n) (e : Bond n) : incident j ≠ skip e := by
  intro h
  exact (Fin.succ_ne_zero _) (congrArg (fun x : Bond (n+1) => x.val.1) h.symm)

/-- Splitting off the first vertex is a bijection of bond labels. -/
def bonds (n : ℕ) : Fin n ⊕ Bond n ≃ Bond (n+1) :=
  Equiv.ofBijective (Sum.elim incident skip) (by
    constructor
    · rintro (i | e) (j | d) h
      · exact congrArg Sum.inl (incident_inj h)
      · exact (incident_ne_skip i d h).elim
      · exact (incident_ne_skip j e h.symm).elim
      · exact congrArg Sum.inr (skip_inj h)
    · rintro ⟨⟨i,j⟩,h⟩
      change i < j at h
      induction j using Fin.cases with
      | zero => exact False.elim (Fin.not_lt_zero _ h)
      | succ j =>
        induction i using Fin.cases with
        | zero => exact ⟨.inl j,rfl⟩
        | succ i => exact ⟨.inr ⟨(i,j),Fin.succ_lt_succ_iff.mp h⟩,rfl⟩)

theorem bond_prod (f : Bond (n+1) → ℂ) :
    ∏ e, f e = (∏ j, f (incident j)) * ∏ e, f (skip e) := by
  rw [← (bonds n).prod_comp f,Fintype.prod_sum_type]
  rfl

/-- No diagonal couplings are counted. -/
theorem bond_count (n : ℕ) : Fintype.card (Bond n) = n.choose 2 := by
  induction n with
  | zero => simp [Bond]
  | succ n ih =>
    rw [← Fintype.card_congr (bonds n),Fintype.card_sum,Fintype.card_fin,ih,
      Nat.choose_succ_succ,Nat.choose_one_right]

end Qatlib.Papers.QAOADepthCut22.MainResults.Cavity
