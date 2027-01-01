/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Placement

@[expose] public section

/-!
# Lifting a compiled gate through a logical change of layout

The supplied permutation is solely a description of where every bit
already lies. A placement witness for the very same wires is required
for each spectator label.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Native

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D n b g m q : ℕ}

variable {N : ℕ} {I J K : Type}

theorem pack_trans (e : I ↪ Reg n) (f : Reg n ↪ Reg N) :
    pack f * pack e = pack (e.trans f) := by
  ext x i
  rw [packed_column]
  rfl

variable [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
variable {e : I ↪ Reg n} {d : K ↪ Reg N} {w : Fin n ↪ Fin N}
  {U : Matrix I I ℂ} {V : Matrix K K ℂ}

/-- Placement on each spectator fiber yields a single legal larger gate
list with no increase in length. -/
theorem Compiles.lift (hc : Compiles e U g) (p : J × I ≃ K)
    (f : J → Reg n ↪ Reg N) (hp : ∀ j, Placement w (f j))
    (hd : ∀ j i, d (p (j,i)) = f j (e i))
    (hv : ∀ a b, V (p a) (p b) = ((1 : Matrix J J ℂ) ⊗ₖ U) a b) :
    Compiles d V g := by
  obtain ⟨gs,hl,hg,he⟩ := hc
  refine ⟨gs.map (route w),routed_legal _ hl,by simpa using hg,?_⟩
  ext x y
  obtain ⟨⟨j,i⟩,rfl⟩ := p.surjective y
  have hx : reflectionProgramMatrix (gs.map (route w)) * pack (e.trans (f j)) =
      pack (e.trans (f j)) * U := by
    rw [←pack_trans e (f j),←Matrix.mul_assoc,(hp j).program hl,Matrix.mul_assoc,
      he,←Matrix.mul_assoc]
  rw [packed_column,show d (p (j,i)) = (e.trans (f j)) i from hd j i,
    ←packed_column (e.trans (f j)) (reflectionProgramMatrix
    (gs.map (route w))) x i,hx,Matrix.mul_apply,Matrix.mul_apply,
    ←p.sum_comp (fun a => pack d x a * V a (p (j,i))),Fintype.sum_prod_type]
  simp only [hv,Matrix.kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  simp [pack,hd]

end Qatlib.Papers.LindbladSim16.MainResults.Native
