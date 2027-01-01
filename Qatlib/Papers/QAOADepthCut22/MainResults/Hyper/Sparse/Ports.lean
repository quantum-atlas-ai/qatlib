/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Saturated
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# An explicit auxiliary layer with fixed labels

Every potential port has k private children. Its remaining endpoint is
the old site if a new incidence is needed and a private placeholder
otherwise. Consecutive inputs therefore use the very same registers.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Function Sum

/-- A site and the index of a potential new edge there. -/
abbrev Port (V : Type) (D : ℕ) := V × Fin (D+1)

/-- All old sites, private children and placeholders in the next layer. -/
abbrev Larger (V : Type) (k D : ℕ) := V ⊕ Port V D × Option (Fin k)

/-- Labels of all old edges and all the new ports. -/
abbrev Labels (E V : Type) (D : ℕ) := E ⊕ Port V D

variable {V E : Type} {k D : ℕ}

/-- The fresh children assigned exclusively to one port. -/
def child (i : Port V D) : Fin k ↪ Larger V k D :=
  ⟨fun j => inr (i,some j),by intro j s he; simpa using he⟩

variable [DecidableEq V] [Fintype E] (H : E → Finset V)

/-- The first ports at a site fill precisely the slack in its degree. -/
def vacant (i : Port V D) := i.2.val < D+1 - (starAt H i.1).card

instance (i : Port V D) : Decidable (vacant H i) := by unfold vacant; infer_instance

/-- The endpoint of a port other than its k private children. -/
def mount (i : Port V D) : Larger V k D :=
  if vacant H i then inl i.1 else inr (i,none)

/-- Extend each site by enough fresh branches to attain degree D+1. -/
def attach (k D : ℕ) : Labels E V D → Finset (Larger V k D)
  | inl e => (H e).map Embedding.inl
  | inr i => insert (mount H i) (Finset.univ.map (child i))

/-- An original vertex can meet only its own active ports. -/
theorem core_port (i : Port V D) (v : V) :
    inl v ∈ attach H k D (inr i) ↔ vacant H i ∧ v = i.1 := by
  by_cases h : vacant H i <;> simp [attach,mount,h,Finset.mem_map,child]

/-- Each private site has at most one incident edge label. -/
theorem private_port (i : Port V D) (s : Option (Fin k)) (e : Labels E V D)
    (he : inr (i,s) ∈ attach H k D e) : e = inr i := by
  cases e with
  | inl e => simp [attach,Finset.mem_map] at he
  | inr j =>
    rw [attach,Finset.mem_insert,Finset.mem_map] at he
    rcases he with he|⟨t,_,he⟩
    · unfold mount at he
      split at he
      · contradiction
      · exact congrArg inr (congrArg Prod.fst (Sum.inr.inj he)).symm
    · exact congrArg inr (congrArg Prod.fst (Sum.inr.inj he))

/-- This explicit layer satisfies the pendant conditions. -/
theorem pendant (k D : ℕ) :
    Pendant H (attach H k D) Embedding.inl Embedding.inl where
  old e := rfl
  single := by
    rintro (e|i) h v w hv hw
    · exact (h ⟨e,rfl⟩).elim
    · exact ((core_port H i v).mp hv).2.trans ((core_port H i w).mp hw).2.symm
  leaf := by
    rintro (v|⟨i,s⟩) h e f he hf
    · exact (h ⟨v,rfl⟩).elim
    · exact (private_port H i s e he).trans (private_port H i s f hf).symm

/-- Clause width stays exactly k+1 on active and inactive ports. -/
theorem uniform_attach (hu : uniform H k) : uniform (attach H k D) k := by
  rintro (e|i)
  · simpa only [attach,Finset.card_map] using hu e
  · have h : mount H i ∉ Finset.univ.map (child (k := k) i) := by
      by_cases h : vacant H i <;> simp [mount,h,Finset.mem_map,child]
    rw [attach,Finset.card_insert_of_notMem h,Finset.card_map,Finset.card_univ,Fintype.card_fin]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
