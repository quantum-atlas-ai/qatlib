/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.AdiabNoSign20.MainResults.RelatedQueries
public import Qatlib.Papers.AdiabNoSign20.MainResults.SourceModel
import Mathlib.Tactic

/-!
# Sparse Hamiltonian row answers and common-randomness reduction

[Hastings2021AdiabNoSign], §2.1, uses a fixed response with diagonal W and no
neighbors in the added padding block. Forwarded queries retrieve the true diagonal
and nonzero off-diagonal coefficients of the chosen Hamiltonian row. In a finite
coupling, the success probability lost is at most the mass of inconsistent transcripts.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.AdiabNoSign20.MainResults.RelatedQueries

open Qatlib.Papers.AdiabNoSign20.MainResults.SourceModel
open Qatlib.Concepts.QueryComplexity.AdaptiveInfo.ClassicalDefs
open scoped BigOperators

/-- The oracle returns a diagonal value and a coefficient for each of its listed
off-diagonal neighbors. A listed entry may round to zero at the requested precision. -/
structure Row (V : Type) where
  diagonal : ℝ
  labels : Finset V
  coefficient : (v : V) → v ∈ labels → ℝ

variable {V : Type} [Fintype V] [DecidableEq V]

/-- One call returns exactly the neighbors of the queried state. The chosen numerical
encoding applies separately to the diagonal and to each returned matrix element. -/
def queryRow (encode : ℝ → ℝ) (H : ℝ → Hamiltonian V) (q : V × ℝ) : Row V where
  diagonal := encode (H q.2 q.1 q.1)
  labels := Finset.univ.filter (fun v => v ≠ q.1 ∧ H q.2 v q.1 ≠ 0)
  coefficient v _ := encode (H q.2 v q.1)

/-- The neighbor labels are determined before rounding the matrix coefficients. -/
theorem query_row_neighbor (encode : ℝ → ℝ) (H : ℝ → Hamiltonian V) (q : V × ℝ) (v : V) :
    v ∈ (queryRow encode H q).labels ↔ v ≠ q.1 ∧ H q.2 v q.1 ≠ 0 := by
  simp [queryRow]

/-- The paper's padding response has a fixed encoded diagonal and no neighbors. -/
def paddingRow (W : ℝ) : Row V where
  diagonal := W
  labels := ∅
  coefficient v hv := False.elim (Finset.notMem_empty v hv)

/-- For an actual AdNSP path, only queries inside its parameter interval are forwarded.
The simulator starts at an initial ground-state address; unrelated guesses receive the
fixed padding response. The bound holds for every accuracy of the reported coefficients. -/
theorem sparse_simulator_budget {params : AdNSPParameters} {N : ℕ} (inst : AdNSPInstance V params N)
    (encode : ℝ → ℝ) (W : ℝ) (t : Tree V (Set.Icc inst.a inst.b) (Row V) V)
    (n : ℕ) (h : Within n t) :
    let initial := Classical.choose inst.endpoint.1
    let sim := restrictTree Row.labels (paddingRow (encode W)) initial t {initial} ∅
    (run (fun q => queryRow encode inst.H (q.1,q.2.val)) sim).2 ≤ n ∧
      OnlyRelated Row.labels sim {initial} :=
  related_query_budget _ _ _ _ _ _ _ h

variable {R S A Y : Type} [Fintype R] [Nonempty R]

omit [Fintype V] in
/-- For uniform finite joint randomness, exact agreement on all consistent transcripts
bounds the loss in success probability by the inconsistent fraction of seeds. -/
theorem consistent_success_probability (neighbors : A → Finset V) (fixed : A) (fallback : Y)
    (oracle padded : R → V × S → A) (tree : R → Tree V S A Y) (initial : R → V) (correct : R → Y) :
    let succeeds (r : R) := (run (padded r) (tree r)).1 = correct r
    let simSucceeds (r : R) := (run (oracle r) (restrictTree neighbors fixed fallback (tree r)
      {initial r} ∅)).1 = correct r
    let good (r : R) := Consistent neighbors fixed (oracle r) (padded r) (tree r) {initial r} ∅
    let fraction (p : R → Prop) := (Nat.card {r : R // p r} : ℝ) / Fintype.card R
    fraction succeeds - fraction (fun r => ¬good r) ≤ fraction simSucceeds := by
  classical
  dsimp only
  let win (r : R) := (run (padded r) (tree r)).1 = correct r
  let win' (r : R) := (run (oracle r) (restrictTree neighbors fixed fallback (tree r)
    {initial r} ∅)).1 = correct r
  let good (r : R) := Consistent neighbors fixed (oracle r) (padded r) (tree r) {initial r} ∅
  have h (r : R) (hs : win r) : win' r ∨ ¬good r := by
    by_cases hg : good r
    · exact Or.inl ((consistent_run _ _ _ _ _ _ _ _ hg).1.trans hs)
    · exact Or.inr hg
  let f (r : {r : R // win r}) : {r : R // win' r} ⊕ {r : R // ¬good r} :=
    if hw : win' r.val then Sum.inl ⟨r.val,hw⟩ else Sum.inr ⟨r.val,(h r.val r.property).resolve_left hw⟩
  have forget (r : {r : R // win r}) : Sum.elim Subtype.val Subtype.val (f r) = r.val := by
    dsimp [f]; split <;> rfl
  have inj : Function.Injective f := by
    intro r s hrs
    apply Subtype.ext
    rw [← forget r, ← forget s, hrs]
  have hc := Nat.card_le_card_of_injective f inj
  rw [Nat.card_sum] at hc
  change (Nat.card {r : R // win r} : ℝ) / _ - (Nat.card {r : R // ¬good r} : ℝ) / _ ≤
    (Nat.card {r : R // win' r} : ℝ) / _
  rw [←sub_div,div_le_div_iff_of_pos_right (by positivity)]
  exact sub_le_iff_le_add.mpr (by exact_mod_cast hc)

end Qatlib.Papers.AdiabNoSign20.MainResults.RelatedQueries
