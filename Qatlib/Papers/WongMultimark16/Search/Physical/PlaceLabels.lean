/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.OrbitTag
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Realizing every unordered pair by a chart

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n : ℕ} {u v w z : Vertex m} {F G : Finset (Vertex m)} {i j : Fin 5}

namespace Placement

/-- Embedding from two pairwise distinct labels. -/
def labels2 {a b : Label m}
    (hab : a ≠ b) :
    Fin 2 ↪ Label m where
  toFun := ![a,b]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all

/-- Embedding from three pairwise distinct labels. -/
def labels3 {a b c : Label m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ Label m where
  toFun := ![a,b,c]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all

/-- Embedding from four pairwise distinct labels. -/
def labels4 {a b c d : Label m}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Fin 4 ↪ Label m where
  toFun := ![a,b,c,d]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all

/-- A directed chain in the order u then v. -/
theorem as_chain (h : u.2.val = v.1) (hn : v.2.val ≠ u.1) :
    Shows 4 {u,v} := by
  obtain ⟨a,b,ha⟩ := u
  obtain ⟨c,d,hc⟩ := v
  change b = c at h
  subst c
  exact ⟨labels3 ha.symm hn.symm hc.symm,rfl⟩

/-- Exhaustion by the five diagrams, including the case where only
the opposite enumeration of the pair runs along the chain. -/
theorem exhaustion (hn : u ≠ v) : ∃ i, Shows i {u,v} := by
  by_cases h : u.1 = v.1
  · have he : u.2.val ≠ v.2.val := fun he => hn (same.mpr ⟨h,he⟩)
    obtain ⟨a,b,ha⟩ := u
    obtain ⟨c,d,hc⟩ := v
    change a = c at h
    subst c
    exact ⟨0,labels3 ha.symm hc.symm he,rfl⟩
  by_cases hh : u.2.val = v.2.val
  · obtain ⟨a,b,ha⟩ := u
    obtain ⟨c,d,hc⟩ := v
    change b = d at hh
    subst d
    exact ⟨2,labels3 h ha.symm hc.symm,rfl⟩
  by_cases hp : u.2.val = v.1
  · by_cases hq : v.2.val = u.1
    · have hv : v = Simplex.flip u := same.mpr ⟨hp.symm,hq⟩
      rw [hv]
      exact ⟨1,labels2 u.2.property.symm,rfl⟩
    exact ⟨4,as_chain hp hq⟩
  by_cases hq : v.2.val = u.1
  · rw [Finset.pair_comm]
    exact ⟨4,as_chain hq hp⟩
  exact ⟨3,labels4 h u.2.property.symm (Ne.symm hq) (Ne.symm hp) v.2.property.symm hh,rfl⟩

end Placement

end Qatlib.Papers.WongMultimark16.Search.Physical
