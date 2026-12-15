/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

/-!
# Sequential ancilla emission for an open-boundary MPS

Section 5, Theorem 13 of arXiv:quant-ph/0608197v2 uses the matrix slices associated
with each emitted basis label. The realization here has a fixed ancilla
type, which can be used for tensors padded to a common bond dimension.
Reading the emitted sites and the terminal ancilla in the basis extracts
the corresponding open-boundary product entry.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.MatrixProd07.SequentialEmitter

variable {A S : Type*}

/-- The emitted-site block of an operation from the ancilla to ancilla and site. -/
def siteBlock (V : Matrix (A × S) A ℂ) (s : S) : Matrix A A ℂ :=
  fun a b => V (a, s) b

/-- Package the physical-label slices of an MPS tensor as an ancilla emission. -/
def packEmitter (M : S → Matrix A A ℂ) : Matrix (A × S) A ℂ :=
  fun p b => M p.2 p.1 b

/-- Physical-label slices are preserved by the tensor-to-emitter packaging. -/
theorem siteBlock_packEmitter (M : S → Matrix A A ℂ) (s : S) :
    siteBlock (packEmitter M) s = M s := rfl

variable [Fintype A]

/-- Carry out one ancilla-to-site operation on the full joint output register. -/
noncomputable def emit (V : Matrix (A × S) A ℂ) (ψ : QState A) : QState (A × S) :=
  V *ᵥ ψ

/-- Run the successive emitters along a specified string of emitted basis labels. -/
noncomputable def runBranches :
    List (Matrix (A × S) A ℂ × S) → QState A → QState A
  | [], ψ => ψ
  | (V, s) :: tail, ψ => runBranches tail (fun a => emit V ψ (a, s))

/-- One branch is the matrix-vector action of the physical-label block. -/
theorem emit_siteBlock (V : Matrix (A × S) A ℂ) (s : S) (ψ : QState A) :
    (fun a => emit V ψ (a, s)) = siteBlock V s *ᵥ ψ := rfl

/-- The sequential branch acts by the open-boundary product, with the last block on the left. -/
theorem runBranches_eq_product (steps : List (Matrix (A × S) A ℂ × S))
    [DecidableEq A] (ψ : QState A) :
    runBranches steps ψ = ((steps.map fun p => siteBlock p.1 p.2).reverse.prod) *ᵥ ψ := by
  induction steps generalizing ψ with
  | nil => simp [runBranches]
  | cons head tail ih =>
    rcases head with ⟨V, s⟩
    rw [runBranches, emit_siteBlock, ih]
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, Matrix.mulVec_mulVec]

/-- With basis boundary states, terminal postselection reads the corresponding MPS matrix entry. -/
theorem terminal_amplitude [DecidableEq A]
    (steps : List (Matrix (A × S) A ℂ × S)) (aIn aOut : A) :
    runBranches steps (Ket aIn) aOut =
      ((steps.map fun p => siteBlock p.1 p.2).reverse.prod) aOut aIn := by
  rw [runBranches_eq_product]
  simp only [Matrix.mulVec, dotProduct, Ket]
  rw [Finset.sum_eq_single aIn]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- The joint Gram matrix of the emitter sums the Gram matrices of the site blocks. -/
theorem emitter_gram [Fintype S] (V : Matrix (A × S) A ℂ) :
    V.conjTranspose * V =
      ∑ s : S, (siteBlock V s).conjTranspose * siteBlock V s := by
  classical
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, siteBlock,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- Left-canonical MPS tensors package into an isometric ancilla-to-site emitter. -/
theorem packEmitter_isometry [Fintype S] [DecidableEq A] (M : S → Matrix A A ℂ)
    (canonical : ∑ s : S, (M s).conjTranspose * M s = 1) :
    (packEmitter M).conjTranspose * packEmitter M = 1 := by
  simpa only [emitter_gram, siteBlock_packEmitter] using canonical

/-- Retain all emitted physical registers and the terminal ancilla coherently. -/
noncomputable def jointEmission {L : ℕ} (V : Fin L → Matrix (A × S) A ℂ) (ψ : QState A) :
    QState (A × (Fin L → S)) :=
  fun p => runBranches (List.ofFn fun i => (V i, p.2 i)) ψ p.1

/-- The joint output amplitudes are the ordered MPS coefficients with the right virtual
boundary still open. -/
theorem joint_amplitude {L : ℕ} [DecidableEq A] (V : Fin L → Matrix (A × S) A ℂ)
    (aIn aOut : A) (labels : Fin L → S) :
    jointEmission V (Ket aIn) (aOut, labels) =
      (((List.ofFn fun i => (V i, labels i)).map
          fun p => siteBlock p.1 p.2).reverse.prod) aOut aIn :=
  terminal_amplitude _ _ _

/-- The physical output after terminal ancilla postselection along an arbitrary ancilla vector. -/
noncomputable def postselectAncilla {L : ℕ} (V : Fin L → Matrix (A × S) A ℂ)
    (ψIn ψOut : QState A) : QState (Fin L → S) :=
  fun labels => Inner ψOut (fun a => jointEmission V ψIn (a, labels))

/-- Contracting the sequential register against any terminal ancilla vector gives Eq. (21)
with the corresponding input and output boundary vectors. -/
theorem postselect_eq_boundary {L : ℕ} [DecidableEq A]
    (V : Fin L → Matrix (A × S) A ℂ) (ψIn ψOut : QState A) (labels : Fin L → S) :
    postselectAncilla V ψIn ψOut labels =
      Inner ψOut
        (((List.ofFn fun i => (V i, labels i)).map
          fun p => siteBlock p.1 p.2).reverse.prod *ᵥ ψIn) := by
  change Inner ψOut (runBranches (List.ofFn fun i => (V i, labels i)) ψIn) = _
  rw [runBranches_eq_product]

/-- If every branch ends on the designated ancilla basis state, the coherent output factors
into that clean ancilla and the open-boundary physical output. -/
theorem terminal_decoupling {L : ℕ} [DecidableEq A] (V : Fin L → Matrix (A × S) A ℂ)
    (ψ : QState A) (aOut : A)
    (clean : ∀ b labels, b ≠ aOut → jointEmission V ψ (b, labels) = 0) :
    jointEmission V ψ =
      fun p => Ket aOut p.1 * jointEmission V ψ (aOut, p.2) := by
  funext p
  rcases p with ⟨b, labels⟩
  by_cases h : b = aOut
  · subst b
    simp [Ket]
  · rw [clean b labels h]
    simp [Ket, h]

end Qatlib.Papers.MatrixProd07.SequentialEmitter
