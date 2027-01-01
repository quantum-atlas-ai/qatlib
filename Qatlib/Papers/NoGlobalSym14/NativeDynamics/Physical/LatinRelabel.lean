/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.LatinAction
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Intercalate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Preserving the four cells of an intercalate

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph


namespace Latin

variable {A : Type} {L : Board A} {i j k : Fin 3} {a b : A}

variable (σ : Equiv.Perm (Fin 3)) (π : Fin 3 → Equiv.Perm A)

/-- The induced action on all triples of labels. -/
def relabel : Equiv.Perm (Fin 3 → A) where
  toFun x j := π (σ.symm j) (x (σ.symm j))
  invFun t i := (π i).symm (t (σ i))
  left_inv x := by funext i; simp
  right_inv y := by funext j; simp

/-- Evaluate in the transformed coordinate. -/
theorem label (x : Fin 3 → A) (i : Fin 3) :
    relabel σ π x (σ i) = π i (x i) := by simp [relabel]

/-- Splicing is intrinsic to the three directions. -/
theorem commute (x y : Fin 3 → A) (i : Fin 3) :
    splice (relabel σ π x) (relabel σ π y) (σ i) = relabel σ π (splice x y i) := by
  funext k
  obtain ⟨j,rfl⟩ := σ.surjective k
  by_cases h : j = i
  · subst j
    simp [splice,label]
  · simp [splice,label,h]

variable {σ π} {f : graph L ≃g graph L}

/-- On cells, relabeling agrees with the original automorphism. -/
theorem cell_label (hf : Acts f σ π) (x : Cell L) :
    relabel σ π x.val = (f x).val := by
  funext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  exact (label σ π x.val i).trans (hf x i).symm

/-- Relabeling preserves membership in the board in both directions. -/
theorem valid_iff (hf : Acts f σ π) (x : Fin 3 → A) :
    L.valid x ↔ L.valid (relabel σ π x) := by
  constructor
  · intro hx
    exact (cell_label hf ⟨x,hx⟩).symm ▸ (f ⟨x,hx⟩).property
  · intro hx
    obtain ⟨y,hy⟩ := f.surjective ⟨relabel σ π x,hx⟩
    have e : y.val = x := (relabel σ π).injective
      ((cell_label hf y).trans (congrArg Subtype.val hy))
    exact e ▸ y.property

/-- Intercalates correspond bijectively before and after relabeling. -/
theorem alt_iff (hf : Acts f σ π) (x y : Fin 3 → A) :
    alternative L x y ↔ alternative L (relabel σ π x) (relabel σ π y) := by
  constructor
  · rintro ⟨hu,hv⟩
    constructor
    · intro k
      obtain ⟨i,rfl⟩ := σ.surjective k
      rw [label,label]
      exact (π i).injective.ne (hu i)
    · intro k
      obtain ⟨i,rfl⟩ := σ.surjective k
      rw [commute,← valid_iff hf]
      exact hv i
  · rintro ⟨hu,hv⟩
    constructor
    · intro i
      have h := hu (σ i)
      rw [label,label] at h
      exact fun he => h (congrArg (π i) he)
    · intro i
      rw [valid_iff hf,← commute]
      exact hv (σ i)

end Latin

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
