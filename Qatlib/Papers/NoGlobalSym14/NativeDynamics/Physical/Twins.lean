/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Access
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit dense family outside the positive-μ regime

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder


namespace Boundary

open ScalarModels
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n k l m : ℕ} {u v w : V} {γ t E s q : ℝ}

/-- Two disjoint copies of Kₜ, labeled by a binary component and
a within-component coordinate. -/
def twins (t : ℕ) : SimpleGraph (Fin 2 × Fin t) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := by
    constructor
    exact fun _ _ h => ⟨h.1.symm,h.2.symm⟩
  loopless := by
    constructor
    exact fun _ h => h.2 rfl

/-- The displayed adjacency rule is decidable on the actual vertices. -/
instance twin_decidable (t : ℕ) : DecidableRel (twins t).Adj :=
  fun u v => inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2))

/-- Embed an index in a fixed component. -/
def row (t : ℕ) (a : Fin 2) : Fin t ↪ Fin 2 × Fin t where
  toFun j := (a,j)
  inj' := fun _ _ h => congrArg Prod.snd h

/-- The neighbor set is a single row with the vertex itself removed. -/
theorem twin_neighbors (t : ℕ) (x : Fin 2 × Fin t) :
    (twins t).neighborFinset x =
      (Finset.univ.erase x.2).map (row t x.1) := by
  ext y
  rw [mem_neighborFinset,Finset.mem_map]
  change (x.1 = y.1 ∧ x.2 ≠ y.2) ↔ _
  constructor
  · intro h
    exact ⟨y.2,Finset.mem_erase.mpr ⟨h.2.symm,Finset.mem_univ _⟩,Prod.ext h.1 rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨rfl,(Finset.mem_erase.mp ha).1.symm⟩

/-- Two adjacent vertices exclude just two positions in their row. -/
theorem twin_common (t : ℕ) (x y : Fin 2 × Fin t) (h : (twins t).Adj x y) :
    ((twins t).commonNeighbors x y).toFinset =
      ((Finset.univ.erase x.2).erase y.2).map (row t x.1) := by
  change x.1 = y.1 ∧ x.2 ≠ y.2 at h
  ext v
  rw [Set.mem_toFinset,mem_commonNeighbors,Finset.mem_map]
  change ((x.1 = v.1 ∧ x.2 ≠ v.2) ∧ (y.1 = v.1 ∧ y.2 ≠ v.2)) ↔ _
  constructor
  · rintro ⟨a,b⟩
    exact ⟨v.2,Finset.mem_erase.mpr ⟨b.2.symm,Finset.mem_erase.mpr
      ⟨a.2.symm,Finset.mem_univ _⟩⟩,Prod.ext a.1 rfl⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨hv,hu⟩ := Finset.mem_erase.mp ha
    exact ⟨⟨rfl,(Finset.mem_erase.mp hu).1.symm⟩,h.1.symm,hv.symm⟩

/-- The actual disjoint graph satisfies the SRG equations with μ=0. -/
theorem twin_parameters (t : ℕ) : (twins t).IsSRGWith (2*t) (t-1) (t-2) 0 where
  card := by simp
  regular := by
    intro x
    rw [← card_neighborFinset_eq_degree,twin_neighbors,Finset.card_map,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  of_adj := by
    intro x y h
    have hn : x.2 ≠ y.2 := h.2
    rw [← Set.toFinset_card,twin_common t x y h,Finset.card_map,Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨hn.symm,Finset.mem_univ _⟩),Finset.card_erase_of_mem
      (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  of_not_adj := by
    intro x y hne h
    rw [← Set.toFinset_card,Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro u hu
    rw [Set.mem_toFinset,mem_commonNeighbors] at hu
    have he : x.1 = y.1 := hu.1.1.trans hu.2.1.symm
    exact h ⟨he,fun z => hne (Prod.ext he z)⟩

/-- An order-2t graph of degree t−1 at every positive size t, with
success at most one half for any fixed rate and time. -/
theorem twin_obstruction (t : ℕ) (ht : 0 < t) (w : Fin 2 × Fin t) (γ time : ℝ) :
    success (twins t) w γ time ≤ 1/2 :=
  half (twin_parameters t) (by omega) w γ time

end Boundary

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
