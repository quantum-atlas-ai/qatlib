/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Bonds

@[expose] public section

/-!
# Finite contraction of the fourteen-site tree

The contraction is an exact reindexing of the full sum for arbitrary
finite history spaces and complex site and edge factors.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults

open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Matrix

namespace TwoLayer

open Filter Topology
open Qatlib.Papers.QAOADepthCut22.MainResults

namespace Transfer

open Definitions
open Message (spin middle left right)
open scoped ComplexConjugate

variable {X : Type}

/-- One first neighbour and its two terminal neighbours. -/
abbrev Bud (X : Type) := X × (Bool → X)

/-- A central endpoint and its two outward branches. -/
abbrev Arm (X : Type) := X × (Bool → Bud X)

/-- Read the branch data as a function on the seven-site register. -/
def unpack (a : Arm X) : Side → X
  | none => a.1
  | some (i,none) => (a.2 i).1
  | some (i,some j) => (a.2 i).2 j

/-- The product register consisting of the two rooted arms, with no
constraint on any of the fourteen site histories. -/
def layout (X : Type) : (Arm X × Arm X) ≃ (Node → X) where
  toFun a t := unpack (if t.1 then a.2 else a.1) t.2
  invFun w :=
    let side := fun i => (w (i,none),fun j =>
      (w (i,some (j,none)),fun k => w (i,some (j,some k))))
    (side false,side true)
  left_inv _ := rfl
  right_inv w := by
    funext t
    rcases t with ⟨_|_,_|⟨j,_|k⟩⟩ <;> rfl

variable (w : X → ℂ) (k : X → X → ℂ) (o : X → ℂ)

/-- Contribution of a branch with the incoming bond included. -/
def budTerm (a : X) (b : Bud X) :=
  (w b.1 * k a b.1) * ∏ i, (w (b.2 i) * k b.1 (b.2 i))

/-- Full contribution from a side, excluding the central bond. -/
def armTerm (a : Arm X) := (w a.1 * o a.1) * ∏ i, budTerm w k a.1 (a.2 i)

/- The site factors on a fixed arm. -/
private theorem site_prod (a : Arm X) :
    ∏ i, w (unpack a i) =
      w a.1 * ∏ j, (w (a.2 j).1 * ∏ l, w ((a.2 j).2 l)) := by
  rw [Fintype.prod_option,Fintype.prod_prod_type]
  simp only [Fintype.prod_option]
  rfl

/- Off-center bonds ordered by parent and child. -/
private def links (a : Arm X) :=
  ∏ j, (k a.1 (a.2 j).1 * ∏ l, k (a.2 j).1 ((a.2 j).2 l))

private theorem bond_prod (a b : Arm X) :
    ∏ i, k (layout X (a,b) (ends i).1) (layout X (a,b) (ends i).2) =
      k a.1 b.1 * (links k b * links k a) := by
  rw [Fintype.prod_option,Fintype.prod_prod_type,Fintype.prod_bool]
  simp only [Fintype.prod_prod_type,Fintype.prod_option]
  rfl

private theorem arm_split (a : Arm X) :
    (∏ i, w (unpack a i)) * links k a * o a.1 = armTerm w k o a := by
  rw [site_prod]
  simp only [links,armTerm,budTerm,Finset.prod_mul_distrib]
  ring

/-- Exact product factorization into the two arm contributions and
the single interaction of their roots. -/
theorem separate (a b : Arm X) :
    let r := layout X (a,b)
    (∏ i, w (r i)) * ((∏ i, k (r (ends i).1) (r (ends i).2)) *
      (o (r (false,none)) * o (r (true,none)))) =
    armTerm w k o a * armTerm w k o b * k a.1 b.1 := by
  dsimp only
  rw [bond_prod,Fintype.prod_prod_type,Fintype.prod_bool,← arm_split,← arm_split]
  change ((∏ i, w (unpack b i)) * ∏ i, w (unpack a i)) *
    (k a.1 b.1 * (links k b * links k a) * (o a.1 * o b.1)) = _
  ring

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
