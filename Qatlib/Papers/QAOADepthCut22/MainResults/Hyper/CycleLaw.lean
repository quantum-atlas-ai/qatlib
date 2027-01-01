/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Circuit.Boundary
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Incidence

@[expose] public section

/-!
# A two-regular family for testing a sampling assumption

For the two-variable case, label each edge by its starting site in a
permutation cycle. The hypergraph incidence graph for one long cycle
embeds into the ordinary cycle of twice the length.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sampling

open SimpleGraph Sum

variable {n : ℕ}

/-- One unordered pair from each site to its successor. -/
def pairs (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) := {i, σ i}

/-- Without fixed points every generated clause has two sites and
every site occurs in two clauses. -/
theorem pair_degree {σ : Equiv.Perm (Fin n)} (h : ∀ i, i ≠ σ i) :
    uniform (pairs σ) 1 ∧ regular (pairs σ) 1 := by
  refine ⟨fun i => Finset.card_pair (h i),fun i => ?_⟩
  have he : starAt (pairs σ) i = {i, σ.symm i} := by
    ext e
    rw [mem_starAt, pairs, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_singleton, Equiv.eq_symm_apply]
    simp only [eq_comm]
  rw [he]
  exact Finset.card_pair (fun he => h i (by simpa only [σ.apply_symm_apply] using
    (congrArg σ he).symm))

/-- With no two-cycles the underlying pair sets do not repeat. -/
theorem pair_injective {σ : Equiv.Perm (Fin n)} (h : ∀ i, i ≠ σ (σ i)) :
    Function.Injective (pairs σ) := by
  intro i j he
  have hi : i ∈ pairs σ j := he ▸ (show i ∈ pairs σ i from Finset.mem_insert_self _ _)
  have hj : j ∈ pairs σ i := he.symm ▸ (show j ∈ pairs σ j from Finset.mem_insert_self _ _)
  simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with h₁|h₁
  · exact h₁
  rcases hj with h₂|h₂
  · exact h₂.symm
  exact False.elim (h i (h₁.trans (congrArg σ h₂)))

/-- One cycle on all n+2 sites. -/
def turn (n : ℕ) := Equiv.addRight (1 : Fin (n+2))

/-- A nontrivial cyclic shift has no fixed points. -/
theorem turn_ne (i : Fin (n+2)) : i ≠ turn n i := by
  change i ≠ i + 1
  intro h
  have h' := congrArg Fin.val h
  rw [Fin.val_add_one] at h'
  split at h' <;> simp_all [Fin.ext_iff]

/-- A cycle on three or more sites uses each undirected edge once. -/
theorem turn_distinct (hn : 0 < n) : Function.Injective (pairs (turn n)) := by
  apply pair_injective
  intro i h
  change i = i + 1 + 1 at h
  have h' := congrArg Fin.val h
  simp only [Fin.val_add_one, Fin.ext_iff, Fin.val_last] at h'
  split_ifs at h' <;> omega

private def label (n : ℕ) : Fin (n+2) ⊕ Fin (n+2) → Fin (2*n+4)
  | inl i => ⟨2*i.val, by omega⟩
  | inr e => ⟨2*e.val+1, by omega⟩

private theorem left_incident (i e : Fin (n+2)) (h : i ∈ pairs (turn n) e) :
    (cycleGraph (2*n+4)).Adj (label n (inl i)) (label n (inr e)) := by
  rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
  simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl
  · right
    apply Fin.ext
    rw [Fin.val_add_one]
    simp only [label, Fin.ext_iff, Fin.val_last]
    split <;> omega
  · left
    apply Fin.ext
    rw [Fin.val_add_one]
    change 2 * (e + 1).val = _
    rw [Fin.val_add_one]
    simp only [label, Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega

private def embed (n : ℕ) : (incidence (pairs (turn n))) →g cycleGraph (2*n+4) where
  toFun := label n
  map_rel' := by
    rintro (i|e) (j|d) h
    · exact False.elim h
    · exact left_incident i d h
    · exact (left_incident j e h).symm
    · exact False.elim h

/-- Every incidence cycle for a ring with at least four vertices
has length greater than six, the depth-one requirement. -/
theorem turn_girth (hn : 2 ≤ n) : largeGirth (pairs (turn n)) 1 := by
  intro x w hw
  have hin : Function.Injective (embed n) := by
    change Function.Injective (label n)
    rintro (i|e) (j|d) h <;> simp only [label, Fin.ext_iff, Sum.inl.injEq, Sum.inr.injEq] at *
      <;> omega
  have hg := (hw.map hin).girth_le_length
  rw [Walk.length_map, (Circuit.cycle_boundary n).2.1] at hg
  omega

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sampling
