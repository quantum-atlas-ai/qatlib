/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Words.CircuitLang.WirePerm
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.HistoryConstruction

@[expose] public section

/-!
# Wire permutations on the computational register of the geometric circuit

[AharonovEtAl2007Adiabatic], Section 4.1, inserts adjacent SWAP
gates to move arbitrary two-qubit gates onto the ordered physical
rows. These identities apply to the paper's computational basis
and keep the endpoint ordering of each gate matrix explicit.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Concepts.CircuitLang.WirePerm (permBijUni permConj)
open Qatlib.Concepts.CircuitLang.WireReg (reidxUnitary reidx_apply)
open Qatlib.Foundations.PureStateMath (permMatrix)
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock

/-- A wire permutation sends a basis word to the word obtained by moving each bit with its wire. -/
def wireBits {n : ℕ} (e : Fin n ≃ Fin n) : CompBasis n ≃ CompBasis n :=
  Equiv.arrowCongr e (Equiv.refl (Fin 2))

/-- Reading a permuted word at a target wire reads the original bit at the corresponding source wire. -/
theorem wire_bits_apply {n : ℕ} (e : Fin n ≃ Fin n) (x : CompBasis n) (i : Fin n) :
    wireBits e x i = x (e.symm i) := rfl

/-- Reading a word moved back along a wire permutation uses the forward wire map. -/
theorem wire_bits_symm_apply {n : ℕ} (e : Fin n ≃ Fin n) (x : CompBasis n) (i : Fin n) :
    (wireBits e).symm x i = x (e i) := rfl

/-- A wire permutation changes the two addresses and leaves the ordered payload unchanged. -/
def renameGate {n : ℕ} (e : Fin n ≃ Fin n) (g : TwoQubitGate n) : TwoQubitGate n :=
  ⟨e g.i, e g.j, fun h => g.hij (e.injective h), g.W, g.unitary⟩

/-- Applying a permuted gate in the original coordinates reads the correspondingly reindexed matrix. -/
theorem rename_gate_entry {n : ℕ} (e : Fin n ≃ Fin n) (g : TwoQubitGate n)
    (x y : CompBasis n) :
    gateMatrix (renameGate e g) x y = gateMatrix g ((wireBits e).symm x) ((wireBits e).symm y) := by
  unfold gateMatrix renameGate
  simp only [wire_bits_symm_apply]
  have hs : (∀ k : Fin n, k ≠ e g.i → k ≠ e g.j → x k = y k) ↔
      (∀ k : Fin n, k ≠ g.i → k ≠ g.j → x (e k) = y (e k)) := by
    constructor
    · intro h k hi hj
      exact h (e k) (fun he => hi (e.injective he)) (fun he => hj (e.injective he))
    · intro h k hi hj
      obtain ⟨k, rfl⟩ := e.surjective k
      exact h k (fun he => hi (congrArg e he)) (fun he => hj (congrArg e he))
  let a := g.W (x (e g.i), x (e g.j)) (y (e g.i), y (e g.j))
  change (if ∀ k : Fin n, k ≠ e g.i → k ≠ e g.j → x k = y k then a else 0) =
    (if ∀ k : Fin n, k ≠ g.i → k ≠ g.j → x (e k) = y (e k) then a else 0)
  by_cases h : ∀ k : Fin n, k ≠ e g.i → k ≠ e g.j → x k = y k
  · rw [ite_eq_left h, ite_eq_left (hs.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hr => h (hs.mpr hr))]

/-- Conjugating an arbitrary matrix by a coordinate permutation evaluates it at the inverse labels. -/
private theorem permutation_conjugation_entry {I : Type} [Fintype I] [DecidableEq I]
    (e : I ≃ I) (A : Matrix I I ℂ) (x y : I) :
    (permMatrix e * A * permMatrix e.symm) x y = A (e.symm x) (e.symm y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm y)]
  · rw [show permMatrix e.symm (e.symm y) y = 1 by simp [permMatrix], mul_one,
      Matrix.mul_apply, Finset.sum_eq_single (e.symm x)]
    · simp [permMatrix, e.apply_symm_apply]
    · intro j _ hj
      have he : x ≠ e j := fun h => hj (by rw [h, e.symm_apply_apply])
      simp [permMatrix, he]
    · simp
  · intro j _ hj
    simp [permMatrix, hj]
  · simp

/-- Actual register permutation conjugates a two-qubit gate to the same payload at its renamed wires. -/
theorem rename_gate_conjugation {n : ℕ} (e : Fin n ≃ Fin n) (g : TwoQubitGate n) :
    permMatrix (wireBits e) * gateMatrix g * (permMatrix (wireBits e))ᴴ =
      gateMatrix (renameGate e g) := by
  rw [permConj]
  ext x y
  rw [permutation_conjugation_entry, rename_gate_entry]

/-- The local two-qubit SWAP exchanges the two coordinates at the indicated wire addresses. -/
def twoWireSwap {n : ℕ} (i j : Fin n) (hij : i ≠ j) : TwoQubitGate n :=
  ⟨i, j, hij, permMatrix (Equiv.prodComm (Fin 2) (Fin 2)),
    permBijUni (Equiv.prodComm (Fin 2) (Fin 2))⟩

/-- The lifted SWAP gate is exactly the permutation of computational words that exchanges its wires. -/
theorem two_wire_swap_matrix {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    gateMatrix (twoWireSwap i j hij) = permMatrix (wireBits (Equiv.swap i j)) := by
  ext x y
  have he : x = wireBits (Equiv.swap i j) y ↔
      (∀ k : Fin n, k ≠ i → k ≠ j → x k = y k) ∧ (x i = y j ∧ x j = y i) := by
    constructor
    · intro h
      subst x
      refine ⟨?_, ?_, ?_⟩
      · intro k hi hj
        rw [wire_bits_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hi hj]
      · rw [wire_bits_apply, Equiv.symm_swap, Equiv.swap_apply_left]
      · rw [wire_bits_apply, Equiv.symm_swap, Equiv.swap_apply_right]
    · rintro ⟨h, hi, hj⟩
      funext k
      rw [wire_bits_apply, Equiv.symm_swap]
      by_cases hki : k = i
      · subst k
        rwa [Equiv.swap_apply_left]
      · by_cases hkj : k = j
        · subst k
          rwa [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          exact h k hki hkj
  simp only [gateMatrix, twoWireSwap, permMatrix, Matrix.of_apply, Equiv.prodComm_apply,
    Prod.swap, Prod.mk.injEq, he]
  let S := ∀ k : Fin n, k ≠ i → k ≠ j → x k = y k
  let P := x i = y j ∧ x j = y i
  change (if S then (if P then (1 : ℂ) else 0) else 0) = (if S ∧ P then 1 else 0)
  by_cases hs : S
  · simp [hs]
  · simp [hs]

/-- The permutation represented by a wire SWAP is its own adjoint. -/
theorem two_wire_swap_adjoint {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (gateMatrix (twoWireSwap i j hij))ᴴ = gateMatrix (twoWireSwap i j hij) := by
  rw [two_wire_swap_matrix, permConj]
  congr 1

/-- Exchanging the display order of a gate's endpoints also exchanges both payload coordinates. -/
def reverseGate {n : ℕ} (g : TwoQubitGate n) : TwoQubitGate n :=
  let e := Equiv.prodComm (Fin 2) (Fin 2)
  ⟨g.j, g.i, g.hij.symm, Matrix.reindex e e g.W, reidxUnitary e g.unitary⟩

/-- The reversed endpoint description gives the identical operation on the full register. -/
theorem reverse_gate_matrix {n : ℕ} (g : TwoQubitGate n) :
    gateMatrix (reverseGate g) = gateMatrix g := by
  ext x y
  simp only [gateMatrix, reverseGate, reidx_apply, Equiv.prodComm_symm, Equiv.prodComm_apply]
  have hs : (∀ k : Fin n, k ≠ g.j → k ≠ g.i → x k = y k) ↔
      (∀ k : Fin n, k ≠ g.i → k ≠ g.j → x k = y k) :=
    ⟨fun h k hi hj => h k hj hi, fun h k hj hi => h k hi hj⟩
  let a := g.W (x g.i, x g.j) (y g.i, y g.j)
  change (if ∀ k : Fin n, k ≠ g.j → k ≠ g.i → x k = y k then a else 0) =
    (if ∀ k : Fin n, k ≠ g.i → k ≠ g.j → x k = y k then a else 0)
  by_cases h : ∀ k : Fin n, k ≠ g.j → k ≠ g.i → x k = y k
  · rw [ite_eq_left h, ite_eq_left (hs.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hr => h (hs.mpr hr))]

end Qatlib.Papers.AdiabEquiv04.MainResults.GeometryClock
