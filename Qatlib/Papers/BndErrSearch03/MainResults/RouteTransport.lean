/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BndErrSearch03.MainResults.Multiplex

@[expose] public section

/-!
# Changing register layouts and composing independent circuits

Moving a child algorithm into a larger workspace changes the indexing
of its gates. For the recursive construction in [HoyerMoscaDeWolf2003,
p. 8] the layer count is invariant under such relabeling.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.BndErrSearch03.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Concepts.AmplitudeSearch.RobustVerify

variable {L R S T : Type} [Fintype R] [DecidableEq R]
  [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

omit [DecidableEq R] [DecidableEq S] in
/-- Matrix products commute with a basis relabeling. -/
theorem rename_mul (e : R ≃ S) (A B : Gate R) :
    reindex e e (A * B) = reindex e e A * reindex e e B := by
  ext i j
  simp only [reindex_apply, submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv e _ _ fun r => by simp

/-- Relabeling both matrix axes preserves unitarity. -/
theorem rename_unitary (e : R ≃ S) {A : Gate R} (h : A ∈ unitaryGroup R ℂ) :
    reindex e e A ∈ unitaryGroup S ℂ := by
  have he : (reindex e e A)ᴴ = reindex e e Aᴴ := rfl
  have hi : A * Aᴴ = 1 := mem_unitaryGroup_iff.mp h
  rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, he, ← rename_mul, hi]
  ext i j
  simp [reindex_apply, Matrix.one_apply]

/-- Transport a routed basis involution to an equivalent record type. -/
def Layer.rename (B : Layer L R) (e : R ≃ S) : Layer L S where
  addr s := B.addr (e.symm s)
  flip s := e (B.flip (e.symm s))
  inv s := by simp [B.inv (e.symm s)]
  stable s := by simp [B.stable]

omit [Fintype R] [Fintype S] in
/-- Transport of the layer agrees with relabeling its matrix. -/
theorem Layer.rename_gate (B : Layer L R) (e : R ≃ S) (x : L → Bool) :
    (B.rename e).gate x = reindex e e (B.gate x) := by
  ext i j
  cases h : x (B.addr (e.symm j)) <;>
    simp [gate, permMatrix, act, rename, reindex_apply, h, Equiv.symm_apply_eq]

namespace Routes

variable {q n : ℕ} {U : (L → Bool) → Gate R}

/-- Relabel all wires of an algorithm without changing its input queries. -/
theorem rename (e : R ≃ S) (h : Routes q U) : Routes q (fun x => reindex e e (U x)) := by
  induction q generalizing U with
  | zero =>
    obtain ⟨A, ha, he⟩ := h
    exact ⟨_, rename_unitary e ha, fun x => by simp only [he]⟩
  | succ n ih =>
    obtain ⟨A, B, D, ha, hd, he⟩ := h
    refine ⟨_, B.rename e, _, rename_unitary e ha, ih hd, fun x => ?_⟩
    simp only [he, rename_mul, Layer.rename_gate]

/-- Leave the second factor of a product unchanged. -/
theorem onLeft (S : Type) [Fintype S] [DecidableEq S] (h : Routes q U) :
    Routes q (fun x => TensorGate (U x) (1 : Gate S)) := by
  have he : (fun x => TensorGate (U x) (1 : Gate S)) =
      fun x => reindex (Equiv.prodComm S R) (Equiv.prodComm S R)
        (TensorGate (1 : Gate S) (U x)) := by
    funext x
    ext ⟨i,r⟩ ⟨j,s⟩
    simp [reindex_apply, tensorGate_apply, mul_comm]
  rw [he]
  exact (h.onRight S).rename _

/-- Independent computations on two registers can be run sequentially
for the sum of their respective numbers of layers. -/
theorem tensor {D : (L → Bool) → Gate S} (h : Routes q U) (d : Routes n D) :
    Routes (q+n) (fun x => TensorGate (U x) (D x)) := by
  have hh := (h.onLeft S).mul (d.onRight R)
  simpa only [tensorGate_mul, mul_one, one_mul] using hh

/-- Tensor powers of independent checker records have a concrete
implementation charging the original algorithm once per record. -/
theorem copies (h : Routes q U) (n : ℕ) :
    Routes (n*q) (fun x => parallelCheck n (U x)) := by
  induction n with
  | zero =>
    rw [zero_mul]
    refine ⟨1, (unitaryGroup _ ℂ).one_mem, fun x => ?_⟩
    ext i j
    simp [parallelCheck, Matrix.one_apply, Subsingleton.elim i j]
  | succ n ih =>
    have hh := (h.tensor ih).rename (Fin.consEquiv (fun _ : Fin (n+1) => R))
    have he : (fun x => parallelCheck (n+1) (U x)) =
        fun x => reindex (Fin.consEquiv (fun _ : Fin (n+1) => R))
          (Fin.consEquiv (fun _ : Fin (n+1) => R))
          (TensorGate (U x) (parallelCheck n (U x))) := by
      funext x
      ext i j
      simp [parallelCheck, reindex_apply, tensorGate_apply, Fin.prod_univ_succ, Fin.tail]
    rw [he, Nat.succ_mul, Nat.add_comm (n * q) q]
    exact hh

end Routes

end Qatlib.Papers.BndErrSearch03.MainResults.Search
