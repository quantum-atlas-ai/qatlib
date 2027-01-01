/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalSlots.Partition
public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Permutation
public import Qatlib.Papers.LindbladSim16.MainResults.Native.PhaseFlip

@[expose] public section

/-!
# Two signed swaps for each bit plane of a sparse matrix
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalSlots

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists (Slots Sparse)
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)

variable {D d n m q b : ℕ} {A : Operator D} {M : ℝ}

open scoped Classical
open Qatlib.Papers.LindbladSim16.MainResults.Native (sign)

/-- One signed binary digit for each matrix entry. -/
structure Plane (D : ℕ) where
  /-- Whether this digit is nonzero. -/
  enabled : Fin D → Fin D → Bool
  /-- Whether a nonzero digit contributes minus one. -/
  minus : Fin D → Fin D → Bool

namespace Plane

variable (P : Plane D) (U : Ports D) (e : Fin D ≃ Reg n) (c : Shade n)

def matrix : Operator D :=
  Matrix.of fun i j => if P.enabled i j then sign (P.minus i j) else 0

/-- On a retained row the sign is the input digit's sign. Everywhere
else the two branch signs are opposite and hence cancel. -/
def flag (v : Bool) (i : Fin D) :=
  if Front U e c i ∧ P.enabled i (atLine U.row i) then
    P.minus i (atLine U.row i) else v

def word (v : Bool) :=
  SparseLists.matrix (permutation U e c) (fun i => sign (P.flag U e c v i))

theorem unitary (v : Bool) :
    P.word U e c v ∈ Matrix.unitaryGroup _ ℂ ∧ Sparse 1 (P.word U e c v) := by
  refine ⟨SparseLists.matrix_unitary _ _ (fun i => ?_),SparseLists.matrix_sparse _ _⟩
  cases h : P.flag U e c v i <;> simp [sign]

theorem sum (R : Slots d A) (k : Class d n) :
    (∑ v : Bool, (1/2:ℂ) • P.word (ports R k.1) e k.2 v) = part R e k P.matrix := by
  ext i j
  rw [Fintype.sum_bool,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
    part,Matrix.of_apply]
  let T := ports R k.1
  change (1/2:ℂ) * P.word T e k.2 true i j + (1/2:ℂ) * P.word T e k.2 false i j =
    if Edge T e k.2 i j then P.matrix i j else 0
  simp only [word,SparseLists.matrix,Matrix.of_apply,edge_iff]
  by_cases hp : permutation T e k.2 i = j
  · simp only [hp,ite_true,and_true]
    by_cases hf : Front T e k.2 i
    · have hj : atLine T.row i = j := (Edge.forward hf).symm.trans hp
      by_cases hb : P.enabled i j
      · simp only [flag,hf,hj,hb,and_self,ite_true,matrix,Matrix.of_apply]
        ring
      · simp [flag,hf,hj,hb,matrix,sign]
    · simp [flag,hf,sign]
  · simp [hp]

/-- A complete signed bit plane factors into two one-sparse
unitaries for each pair of slots and oriented address class. -/
theorem recover (R : Slots d A) (hz : ∀ i j, A i j = 0 → P.enabled i j = false) :
    (∑ k : Class d n, ∑ v : Bool, (1/2:ℂ) • P.word (ports R k.1) e k.2 v) =
      P.matrix := by
  simp only [P.sum e R]
  exact partition R e _ (fun i j h => by simp [matrix,hz i j h])

end Plane

end Qatlib.Papers.LindbladSim16.MainResults.LocalSlots
