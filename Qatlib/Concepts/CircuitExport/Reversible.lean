/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CircuitExport.ModuleSemantics
public import Qatlib.Concepts.CircuitExport.StaticPrograms

@[expose] public section

/-! Basis-action certificates for reversible source programs and clean local wires. -/

namespace Qatlib.Concepts.CircuitExport

open Qatlib.Foundations.PureStateMath
open scoped Classical

/-- The linear action sending each basis ket to its image under f. -/
noncomputable abbrev basisAction {n : Nat} (f : Reg n → Reg n) : Operator n := permMatrix f

/-- Basis transformations compose in circuit execution order. -/
theorem basisAction_comp {n : Nat} (f g : Reg n → Reg n) :
    basisAction f * basisAction g = basisAction (f ∘ g) := by
  ext row col
  simp [basisAction, permMatrix, Matrix.mul_apply, mul_ite]

/-- Entrywise criterion for a classical controlled permutation on a preserved guard. -/
theorem controlled_basisAction {n k : Nat} (v : View n k) (value : Fin (2 ^ k))
    (f : Reg n → Reg n) (protects : ∀ x, f x ∘ v = x ∘ v) :
    controlled v value (basisAction f) =
      basisAction (fun x => if x ∘ v = pattern value then f x else x) := by
  ext row col
  by_cases hc : col ∘ v = pattern value
  · by_cases hr : row ∘ v = pattern value
    · simp [controlled, basisAction, permMatrix, hc, hr]
    · have ne : row ≠ col := fun h => hr (h ▸ hc)
      have nf : row ≠ f col := fun h => hr (h ▸ (protects col).trans hc)
      simp [controlled, basisAction, permMatrix, hc, hr, Matrix.one_apply, ne, nf]
  · simp [controlled, basisAction, permMatrix, hc, Matrix.one_apply]

/-- Flip exactly one bit of a computational basis state. -/
def flipAt {n : Nat} (i : Fin n) (x : Reg n) : Reg n :=
  fun j => if j = i then !(x i) else x j

/-- A placed single-wire X implements the corresponding basis flip. -/
theorem x_matrix {n : Nat} {slots : List Slot} (b : Bindings slots) (i : Fin n) :
    (Circuit.x (slots := slots) (View.single i)).matrix b = basisAction (flipAt i) := by
  ext row col
  have outside (j : Fin n) : j ∉ Set.range (View.single i) ↔ j ≠ i := by simp [eq_comm]
  have eq : row = flipAt i col ↔ (∀ j, j ≠ i → row j = col j) ∧ row i = !(col i) := by
    constructor
    · rintro rfl
      exact ⟨fun j ne => by simp [flipAt, ne], by simp [flipAt]⟩
    · rintro ⟨others, bit⟩
      funext j
      by_cases h : j = i <;> simp_all [flipAt]
  simp only [Circuit.matrix, View.place, outside, tensorPower, Matrix.of_apply, Fin.prod_univ_one,
    Function.comp_apply, View.single_apply, PauliX, basisAction, permMatrix, eq]
  split <;> simp_all
  rfl

/-- The one-wire positive control tests its selected bit. -/
theorem single_active {n : Nat} (i : Fin n) (x : Reg n) :
    x ∘ View.single i = pattern (1 : Fin (2 ^ 1)) ↔ x i = true := by
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    funext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    exact h

/-- Classical counterpart of a controlled X. -/
def cxBits {n : Nat} (control target : Fin n) (x : Reg n) : Reg n :=
  if x control then flipAt target x else x

/-- A controlled flip adds the control bit to its target over GF(2). -/
theorem cxBits_apply {n : Nat} (c t : Fin n) (x : Reg n) (j : Fin n) :
    cxBits c t x j = if j = t then x t ^^ x c else x j := by
  cases h : x c <;> by_cases same : j = t <;> simp [cxBits, flipAt, h, same]

/-- The two-wire operation has the claimed action on every computational basis input. -/
theorem cx_matrix {n : Nat} {slots : List Slot} (b : Bindings slots) (i j : Fin n) (ne : i ≠ j) :
    (cx i j).matrix b = basisAction (cxBits i j) := by
  rw [cx, whenSet, Circuit.matrix, x_matrix, controlled_basisAction]
  · congr 1
    funext x
    simp only [single_active, cxBits]
  · intro x
    funext k
    simp [flipAt, ne]

/-- All three gates restore the work bit and apply a CNOT to the public high bit. -/
theorem clean_xor_matrix (slots : List Slot) (width : Nat) (wide : 2 ≤ width) (b : Bindings slots) :
    let low : Fin (width + 1) := ⟨0, by omega⟩
    let high : Fin (width + 1) := ⟨width - 1, by omega⟩
    let work := Fin.last width
    (cleanXorCircuit slots width wide).matrix b =
      basisAction (cxBits low work ∘ cxBits work high ∘ cxBits low work) := by
  dsimp only
  let low : Fin (width + 1) := ⟨0, by omega⟩
  let high : Fin (width + 1) := ⟨width - 1, by omega⟩
  have il : low ≠ Fin.last width := fun h => by have := congrArg Fin.val h; change 0 = width at this; omega
  have ih : Fin.last width ≠ high := fun h => by
    have := congrArg Fin.val h
    change width = width - 1 at this
    omega
  simp only [cleanXorCircuit, Circuit.ofList, Circuit.matrix, one_mul]
  rw [cx_matrix b low _ il, cx_matrix b _ high ih, basisAction_comp, basisAction_comp]
  rfl

/-- The full transformation preserves the ancillary wire even on dirty input. -/
theorem clean_xor_bits {n : Nat} (lo hi work : Fin n) (hlw : lo ≠ work) (hhw : hi ≠ work)
    (hlh : lo ≠ hi) (x : Reg n) (j : Fin n) :
    (cxBits lo work ∘ cxBits work hi ∘ cxBits lo work) x j =
      if j = hi then x hi ^^ (x work ^^ x lo) else x j := by
  by_cases jw : j = work
  · subst j
    simp [Function.comp_apply, cxBits_apply, hhw.symm, hlh, hlw]
  · by_cases jh : j = hi <;>
      simp [Function.comp_apply, cxBits_apply, jw, jh, hhw]

/-- No nonzero local output has any amplitude for a clean input, for any public width. -/
theorem clean_xor_returns_zero (slots : List Slot) (n : Nat) (hn : 2 ≤ n) (b : Bindings slots)
    (row : Reg (n + 1)) (col : Reg n) (dirty : row (Fin.last n) = true) :
    (cleanXorCircuit slots n hn).matrix b row (zeroLocals 1 col) = 0 := by
  rw [clean_xor_matrix]
  let lo : Fin (n + 1) := ⟨0, by omega⟩
  let hi : Fin (n + 1) := ⟨n - 1, by omega⟩
  let work := Fin.last n
  have lw : lo ≠ work := fun h => by have := congrArg Fin.val h; change 0 = n at this; omega
  have hw : hi ≠ work := fun h => by have := congrArg Fin.val h; change n - 1 = n at this; omega
  have lh : lo ≠ hi := fun h => by have := congrArg Fin.val h; change 0 = n - 1 at this; omega
  apply ite_eq_right
  intro same
  have hit := congrFun same work
  rw [clean_xor_bits lo hi work lw hw lh, ite_eq_right hw.symm] at hit
  have atWork : (zeroLocals 1 col) work = false := by
    change Fin.addCases col (fun _ : Fin 1 => false) (Fin.natAdd n 0) = false
    rw [Fin.addCases_right]
  simp_all [work]

end Qatlib.Concepts.CircuitExport
