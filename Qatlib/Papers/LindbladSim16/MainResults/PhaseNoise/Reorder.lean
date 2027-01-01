/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise.Modes
public import Qatlib.Papers.LindbladSim16.MainResults.Boolean.Read
public import Qatlib.Papers.LindbladSim16.MainResults.Wires.Sign

@[expose] public section

/-!
# Move the clean computation bits ahead of the data by relabelling gates
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W I J : Type} {n m a b k g : ℕ} {t : ℝ}

open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles Realized pair)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (Net Signals source bits)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants available)

variable {D N c d u v : ℕ} {K : Type}

open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Wires

/-- Reorder a padded computation from constants, sample, data,
scratch to constants, sample, scratch, data. -/
def wire (b n k : ℕ) : Fin (2+(b+n)+k) ↪ Fin (2+b+k+n) where
  toFun i := ⟨if i.val < 2+b then i.val else
    if i.val < 2+b+n then i.val+k else i.val-n,by split_ifs <;> omega⟩
  inj' := by
    intro i j he
    apply Fin.ext
    have h := congrArg Fin.val he
    dsimp only at h
    split_ifs at h <;> omega

def positions (b n k : ℕ) :=
  Equiv.ofBijective (wire b n k) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(wire b n k).injective,by simp only [Fintype.card_fin]; omega⟩)

/-- The corresponding permutation of Boolean registers. -/
def reorder (b n k : ℕ) : Reg (2+(b+n)+k) ↪ Reg (2+b+k+n) :=
  ⟨fun x j => x ((positions b n k).symm j),by
    intro x y h
    funext i
    have he := congrFun h (positions b n k i)
    simpa only [Equiv.symm_apply_apply] using he⟩

theorem reorder_place (b n k : ℕ) : Placement (wire b n k) (reorder b n k) := by
  have he (x : Reg (2+(b+n)+k)) (i : Fin (2+(b+n)+k)) :
      reorder b n k x (wire b n k i) = x i :=
    congrArg x ((positions b n k).symm_apply_apply i)
  refine ⟨he,?_⟩
  intro x i v
  funext j
  obtain ⟨l,rfl⟩ := (positions b n k).surjective j
  change reorder b n k (Function.update x i v) (wire b n k l) =
    Function.update (reorder b n k x) (wire b n k i) v (wire b n k l)
  by_cases h : l=i
  · subst l
    rw [he,Function.update_self,Function.update_self]
  · rw [he,Function.update_of_ne h,Function.update_of_ne ((wire b n k).injective.ne h),he]

end Qatlib.Papers.LindbladSim16.MainResults.PhaseNoise
