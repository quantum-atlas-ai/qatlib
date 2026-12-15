/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.Reduction.ModularReversibleWord

@[expose] public section

/-!
# Clean binary cyclic translations for Fourier readout

[Kitaev1995], Section 5. A translate by a fixed residue is a
guarded modular addition on binary addresses. The explicit
arithmetic word restores its work registers and needs no
cyclic Fourier transform or oracle. The modulus is fixed.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.HspRecovery.ReductionCore

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The little-endian binary representation of a canonical cyclic residue. -/
def cyclicResidueBits {q : ℕ} (w : ℕ) (x : ZMod q) : Reg w := Bits.ofNat w x.val

/-- Binary integer values identify their little-endian bit words. -/
theorem cyclic_lsb_injective (w : ℕ) : Function.Injective (booleanWordLSBValue w) := by
  intro a b h
  have hrev := (bitVecEquiv w).injective (Fin.ext h)
  funext j
  simpa only [Fin.rev_rev] using congrFun hrev (Fin.rev j)

/-- The encoding of a supported residue has its usual unsigned value. -/
theorem cyclic_residue_bits_value {q w : ℕ} [NeZero q] (h : q ≤ 2^w) (x : ZMod q) :
    booleanWordLSBValue w (cyclicResidueBits w x) = x.val := by
  rw [cyclicResidueBits, Bits.ofNat_value, Nat.mod_eq_of_lt (x.val_lt.trans_le h)]

/-- Embed the source shift basis in exactly the physical bit register
provided for the permutation reader. -/
def cyclicResidueRegister {q w : ℕ} [NeZero q] (h : q ≤ 2^w) : ZMod q ↪ Reg w where
  toFun := cyclicResidueBits w
  inj' := fun {x y} he => by
    apply ZMod.val_injective q
    rw [← cyclic_residue_bits_value h x, ← cyclic_residue_bits_value h y, he]

/-- The actual modular addition word for a prescribed shift residue. -/
def cyclicNativeShiftWord {q : ℕ} (w : ℕ) (s : ZMod q) : List (ReflectionGate (w+Native.addWork w+w)) :=
  Native.addWord w (cyclicResidueBits w s) (Bits.ofNat w q)

/-- On every valid basis input this exact word performs the prescribed
translation and returns both work registers to zero. Using one more
bit lets the same word represent a modulus at the data capacity. -/
theorem cyclic_native_shift_word_on_ket {q w : ℕ} [NeZero q] (h : q < 2^w)
    (s x : ZMod q) :
    Run 1 (reflectionCompile (cyclicNativeShiftWord w s))
      (Ket (booleanDAGInput w (Native.addWork w) w (cyclicResidueBits w x) (fun _ => false))) =
    Ket (booleanDAGInput w (Native.addWork w) w (cyclicResidueBits w (x+s)) (fun _ => false)) := by
  have he : Native.addFunction w (cyclicResidueBits w s) (Bits.ofNat w q) (cyclicResidueBits w x) =
      cyclicResidueBits w (x+s) := by
    apply cyclic_lsb_injective
    rw [Native.add_function_value, cyclic_residue_bits_value h.le, Bits.ofNat_value,
      Nat.mod_eq_of_lt h, cyclic_residue_bits_value h.le, cyclic_residue_bits_value h.le,
      ZMod.val_add]
    unfold Arithmetic.totalAdd
    rw [ite_eq_left ⟨Nat.pos_of_ne_zero (NeZero.ne q), x.val_lt⟩]
  rw [cyclicNativeShiftWord, Native.add_basis, he]

/-- A fixed shift word has quadratic native cost and uses no oracle calls. -/
theorem cyclic_native_shift_word_resources {q : ℕ} (w : ℕ) (s : ZMod q) :
    reflectionLegal (cyclicNativeShiftWord w s) ∧
    GateCount (reflectionCompile (cyclicNativeShiftWord w s)) ≤ 1200*w^2+3845*w+1980 ∧
    QueryCount (reflectionCompile (cyclicNativeShiftWord w s)) = 0 := by
  obtain ⟨hlegal, hlen, hquery, hgate, _, _⟩ :=
    Native.add_resources w (cyclicResidueBits w s) (Bits.ofNat w q)
  exact ⟨hlegal, hgate.trans_le hlen, hquery⟩

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
