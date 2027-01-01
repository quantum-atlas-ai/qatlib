/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Transfer.Phase

@[expose] public section

/-!
# The thirteen paired interactions of the depth-two tree

Index each bond by the unique endpoint farther from the central bond,
reserving a separate index for the central bond itself.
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

open Graph

/-- One central bond and twelve outward bonds. -/
abbrev Bond := Option (Bool × Bool × Option Bool)

/-- Ordered pair of sites, with the parent before its child. -/
def ends : Bond → Node × Node
  | none => ((false,none),(true,none))
  | some (s,i,none) => ((s,none),(s,some (i,none)))
  | some (s,i,some j) => ((s,some (i,none)),(s,some (i,some j)))

/-- The underlying unordered edge of a bond. -/
def edge (b : Bond) := s((ends b).1,(ends b).2)

/-- This index exhausts precisely the edge set of the template. -/
theorem bond_image : Finset.univ.image edge = tree id := by decide

/-- No edge occurs with multiplicity in the product. -/
theorem unique_bonds : Function.Injective edge := by
  have he : (Finset.univ.image edge).card = (Finset.univ : Finset Bond).card := by
    rw [bond_image,tree_card]
    simp [Bond]
  exact fun _ _ h => (Finset.card_image_iff.mp he) (Finset.mem_univ _) (Finset.mem_univ _) h

/-- The score sum on the tree explicitly indexed by the thirteen bonds. -/
theorem cut_bonds (w : Node → Bool) :
    cut (tree id) w = ∑ b : Bond, (1 - sgn (w (ends b).1) (w (ends b).2)) / 2 := by
  rw [cut,← bond_image,Finset.sum_image unique_bonds.injOn]
  rfl

/-- A paired cost step on the tree is the product of the individual
bond interactions. The two constant half-angles cancel. -/
theorem paired_phase (γ : ℝ) (x y : Node → Bool) :
    Complex.exp (Complex.I * (γ:ℂ) * (cut (tree id) x : ℂ) +
      -Complex.I * (γ:ℂ) * (cut (tree id) y : ℂ)) =
      ∏ b : Bond, phase γ (x (ends b).1) (y (ends b).1)
        (x (ends b).2) (y (ends b).2) := by
  rw [cut_bonds,cut_bonds,Complex.ofReal_sum,Complex.ofReal_sum,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib,Complex.exp_sum]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [phase]
  congr 1
  push_cast
  rw [signs,signs]
  ring

/-- The original two-layer path phase is the product of its thirteen
two-time bond factors with no spectator normalization. -/
theorem path_factors (γ : Fin 2 → ℝ) (a : Node → Bits 2) :
    pathPhase γ (cut (tree id)) a =
      ∏ b : Bond, link γ (a (ends b).1) (a (ends b).2) := by
  rw [pathPhase_layers, Fin.prod_univ_two,paired_phase,paired_phase,← Finset.prod_mul_distrib]
  rfl

end Transfer

end TwoLayer

end Qatlib.Papers.QAOAOrig14.MainResults
