/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.BranchUnitary.Defs
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Addressed quantum gates for the cyclic uniform state

[Kitaev1995], Section 5. A gate addresses one binary wire and can
be conditioned on a specified subset of the preceding wires. The
semantics is a unitary matrix over the whole binary register.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The numerical computational basis of an `n`-qubit register. -/
abbrev PrefixIndex (n : ℕ) := Fin (2^n)

/-- Split off the most significant bit and index each suffix by
its usual binary value. -/
def prefixAddress (n : ℕ) : Fin 2 × PrefixIndex n ≃ PrefixIndex (n+1) :=
  finProdFinEquiv.trans (finCongr (by rw [pow_succ']))

/-- Reassembling the two parts gives the usual value of the binary word. -/
theorem prefix_address_value (n : ℕ) (b : Fin 2) (x : PrefixIndex n) :
    (prefixAddress n (b,x)).val = x.val + 2^n*b.val := rfl

/-- The zero word has a zero most significant bit and a zero suffix. -/
theorem prefix_address_zero (n : ℕ) : prefixAddress n (0,0) = 0 := by
  apply Fin.ext
  simp [prefix_address_value]

/-- One single-qubit gate, optionally controlled by selected higher bits. -/
inductive PrefixGate : ℕ → Type where
  | head {n : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
      PrefixGate (n+1)
  | suffix {n : ℕ} (on : Option (Fin 2)) (gate : PrefixGate n) : PrefixGate (n+1)

/-- Unit groups are invariant under a relabeling of the matrix basis. -/
private theorem prefix_reindex_unitary {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (U : Matrix I I ℂ)
    (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    Matrix.reindex e e U ∈ Matrix.unitaryGroup J ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU ⊢
  simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    hU, Matrix.submatrix_one_equiv]

/-- A relabeled matrix acts on a relabeled state by the original matrix-vector product. -/
private theorem prefix_reindex_apply {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (U : Matrix I I ℂ) (v : QState J) (x : I) :
    (Matrix.reindex e e U *ᵥ v) (e x) = (U *ᵥ (fun y => v (e y))) x := by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  exact (Equiv.sum_comp e (fun j => U x (e.symm j) * v j)).symm.trans (by simp)

/-- Lift a leading-qubit matrix to the full register. -/
def prefixHeadMatrix (n : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (PrefixIndex (n+1)) (PrefixIndex (n+1)) ℂ :=
  Matrix.reindex (prefixAddress n) (prefixAddress n)
    (TensorGate U (1 : Matrix (PrefixIndex n) (PrefixIndex n) ℂ))

/-- Apply a selected suffix matrix on each coherent branch. -/
def prefixBranchMatrix (n : ℕ) (U : Fin 2 → Matrix (PrefixIndex n) (PrefixIndex n) ℂ) :
    Matrix (PrefixIndex (n+1)) (PrefixIndex (n+1)) ℂ :=
  let e := (Equiv.prodComm (PrefixIndex n) (Fin 2)).trans (prefixAddress n)
  Matrix.reindex e e (Qatlib.Foundations.MatrixGeometry.BranchUnitary.controlled U)

/-- The actual global matrix of an addressed one-qubit operation. -/
def prefixGateMatrix : {n : ℕ} → PrefixGate n → Matrix (PrefixIndex n) (PrefixIndex n) ℂ
  | _, .head U _ => prefixHeadMatrix _ U
  | _, .suffix on g => prefixBranchMatrix _
      (fun b => if on = none ∨ on = some b then prefixGateMatrix g else 1)

/-- Each instruction denotes a unitary, including all conditioned branches. -/
theorem prefix_gate_unitary {n : ℕ} (g : PrefixGate n) :
    prefixGateMatrix g ∈ Matrix.unitaryGroup (PrefixIndex n) ℂ := by
  induction g with
  | head U hU =>
    exact prefix_reindex_unitary _ _ (tensorGate_unitary hU (Submonoid.one_mem _))
  | suffix on g ih =>
    apply prefix_reindex_unitary
    apply Qatlib.Foundations.MatrixGeometry.BranchUnitary.controlled_unitary
    intro b
    split_ifs
    · exact ih
    · exact Submonoid.one_mem _

/-- Apply the leading-qubit gate within one fixed suffix. -/
theorem prefix_head_apply (n : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (v : QState (PrefixIndex (n+1))) (b : Fin 2) (x : PrefixIndex n) :
    (prefixHeadMatrix n U *ᵥ v) (prefixAddress n (b,x)) =
      ∑ c : Fin 2, U b c * v (prefixAddress n (c,x)) := by
  rw [prefixHeadMatrix, prefix_reindex_apply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, tensorGate_apply, Matrix.one_apply]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- Apply a controlled suffix gate within a fixed leading-bit slice. -/
theorem prefix_branch_apply (n : ℕ) (U : Fin 2 → Matrix (PrefixIndex n) (PrefixIndex n) ℂ)
    (v : QState (PrefixIndex (n+1))) (b : Fin 2) (x : PrefixIndex n) :
    (prefixBranchMatrix n U *ᵥ v) (prefixAddress n (b,x)) =
      (U b *ᵥ (fun z => v (prefixAddress n (b,z)))) x := by
  let e := (Equiv.prodComm (PrefixIndex n) (Fin 2)).trans (prefixAddress n)
  change (Matrix.reindex e e (Qatlib.Foundations.MatrixGeometry.BranchUnitary.controlled U)
    *ᵥ v) (e (x,b)) = _
  rw [prefix_reindex_apply]
  exact Qatlib.Foundations.MatrixGeometry.BranchUnitary.controlled_apply U _ x b

/-- Execute the addressed word from left to right, preserving phase coherence. -/
def prefixRun {n : ℕ} : List (PrefixGate n) → QState (PrefixIndex n) → QState (PrefixIndex n)
  | [], v => v
  | g :: gs, v => prefixRun gs (prefixGateMatrix g *ᵥ v)

/-- Concatenation composes the physical state transformations. -/
theorem prefix_run_append {n : ℕ} (gs hs : List (PrefixGate n)) (v : QState (PrefixIndex n)) :
    prefixRun (gs ++ hs) v = prefixRun hs (prefixRun gs v) := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih => exact ih _

/-- Multiplying an entire coherent slice by a scalar commutes with every instruction. -/
theorem prefix_run_smul {n : ℕ} (gs : List (PrefixGate n)) (v : QState (PrefixIndex n)) (c : ℂ) :
    prefixRun gs (c • v) = c • prefixRun gs v := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    simp only [prefixRun, Matrix.mulVec_smul]
    exact ih _

/-- A word with an extra leading control acts exactly on the selected
slice. Unselected slices retain all their amplitudes. -/
theorem prefix_run_suffix {n : ℕ} (on : Option (Fin 2)) (gs : List (PrefixGate n))
    (v : QState (PrefixIndex (n+1))) (b : Fin 2) :
    (fun x => prefixRun (gs.map (PrefixGate.suffix on)) v (prefixAddress n (b,x))) =
      if on = none ∨ on = some b then prefixRun gs (fun x => v (prefixAddress n (b,x)))
      else fun x => v (prefixAddress n (b,x)) := by
  induction gs generalizing v with
  | nil => simp [prefixRun]
  | cons g gs ih =>
    simp only [List.map_cons, prefixRun, prefixGateMatrix, ih]
    have h : (fun x => (prefixBranchMatrix n
        (fun c => if on = none ∨ on = some c then prefixGateMatrix g else 1) *ᵥ v)
          (prefixAddress n (b,x))) =
        (if on = none ∨ on = some b then prefixGateMatrix g else 1) *ᵥ
          (fun x => v (prefixAddress n (b,x))) := funext (prefix_branch_apply n _ v b)
    rw [h]
    split_ifs
    · rfl
    · rw [Matrix.one_mulVec]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
