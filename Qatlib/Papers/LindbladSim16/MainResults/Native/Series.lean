/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Fresh

@[expose] public section

/-!
# Register encoding and gate bounds for repeated short steps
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

/-- Width of the concatenated work registers. -/
def space (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => b + space b r

theorem space_eq (b r : ℕ) : space b r = r*b := by
  induction r with
  | zero => simp [space]
  | succ r ih => rw [space,ih,Nat.succ_mul,add_comm]

variable (e : I ↪ Reg b)

/-- Independent code words ordered to match the chronological series. -/
def many : (r : ℕ) → (Fin r → I) ↪ Reg (space b r)
  | 0 => ⟨fun _ _ => false,fun _ _ _ => Subsingleton.elim _ _⟩
  | r+1 => (Fin.consEquiv (fun _ => I)).symm.toEmbedding.trans (pair e (many r))

theorem many_cons {r : ℕ} (x : I) (y : Fin r → I) :
    many e (r+1) (Fin.cons x y) = pair e (many e r) (x,y) := by
  change pair e (many e r) ((Fin.consEquiv (fun _ => I)).symm
    (Fin.consEquiv (fun _ => I) (x,y))) = _
  rw [Equiv.symm_apply_apply]

theorem many_split {r : ℕ} (x : Fin (r+1) → I) :
    many e (r+1) x = pair e (many e r) (x 0,fun i => x i.succ) := rfl

variable {e} [Fintype I] [DecidableEq I] {d : Fin D ↪ Reg n} {U : Gate I D}

/-- Gate count for independent row registers and a shared data suffix. -/
theorem Compiles.series (hu : Compiles (pair e d) U g) (r : ℕ) :
    Compiles (pair (many e r) d) (Circuit.series U r) (r*g) := by
  induction r with
  | zero =>
    rw [Circuit.series,zero_mul]
    exact Compiles.identity _
  | succ r ih =>
    rw [Circuit.series,Nat.succ_mul,add_comm (r*g)]
    refine (hu.fresh ih).relabel (Circuit.pack I D r) ?_ ?_
    · rintro ⟨⟨x,y⟩,z⟩
      change (regAppendEquiv _ n).symm (many e (r+1) (Fin.cons x y),d z) =
        (regAppendEquiv _ n).symm (pair e (many e r) (x,y),d z)
      rw [many_cons]
      rfl
    · intro a c
      simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]

end Qatlib.Papers.LindbladSim16.MainResults.Native
