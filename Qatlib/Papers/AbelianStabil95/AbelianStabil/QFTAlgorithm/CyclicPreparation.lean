/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.PrefixPreparation
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicPhaseWord
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.FourierConstruct

@[expose] public section

/-!
# Coherent preparation of labeled cyclic Fourier states

[Kitaev1995], Section 5, Equation (24). The binary prefix word
prepares the zero-frequency state. The pairwise controlled
phases then imprint the character of the unchanged first register.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
open Qatlib.Concepts.HspRecovery.AbelianSampling

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- Embed the source cyclic group in the binary register using its
canonical integer representatives. -/
def cyclicAddress {q n : ℕ} [NeZero q] (h : q ≤ 2^n) : ZMod q ↪ PrefixIndex n where
  toFun a := ⟨a.val, a.val_lt.trans_le h⟩
  inj' _ _ hab := ZMod.val_injective q (congrArg Fin.val hab)

/-- Extend a state of two cyclic registers by zero beyond the
valid addresses of either register. -/
def cyclicExtendPair (q n : ℕ) (v : QState (ZMod q × ZMod q)) :
    QState (PrefixIndex n × PrefixIndex n) :=
  fun xy => if xy.1.val < q ∧ xy.2.val < q then v (xy.1.val,xy.2.val) else 0

/-- Execute the uniform-prefix instructions on the second register
of a pair, with the first register untouched. -/
def prefixSecondRun {n : ℕ} :
    List (PrefixGate n) → QState (PrefixIndex n × PrefixIndex n) →
      QState (PrefixIndex n × PrefixIndex n)
  | [], v => v
  | g :: gs, v => prefixSecondRun gs (TensorGate
      (1 : Matrix (PrefixIndex n) (PrefixIndex n) ℂ) (prefixGateMatrix g) *ᵥ v)

/-- Lifting the word acts on its tensor factor and leaves the first
factor's amplitudes unchanged. -/
theorem prefix_second_run_tensor {n : ℕ} (gs : List (PrefixGate n))
    (v w : QState (PrefixIndex n)) :
    prefixSecondRun gs (TensorState v w) = TensorState v (prefixRun gs w) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change prefixSecondRun gs (ApplyGate (TensorGate 1 (prefixGateMatrix g)) (TensorState v w)) =
      TensorState v (prefixRun gs (ApplyGate (prefixGateMatrix g) w))
    rw [applyGate_tensorGate, applyGate_one, ih]

/-- The physical preparation applies the suffix word followed by
the two-register word of addressed conditional phases. -/
def cyclicPrepareRun (q n : ℕ) [NeZero q]
    (v : QState (PrefixIndex n × PrefixIndex n)) : QState (PrefixIndex n × PrefixIndex n) :=
  cyclicPhaseRun q (cyclicPhaseWord n) (prefixSecondRun (prefixPrepareWord n q) v)

/-- The binary address agrees with the source character label inside
the valid prefix. -/
theorem cyclic_address_eq_iff {q n : ℕ} [NeZero q] (h : q ≤ 2^n)
    (x : PrefixIndex n) (a : ZMod q) (hx : x.val < q) :
    (x.val : ZMod q) = a ↔ x = cyclicAddress h a := by
  constructor
  · intro he
    apply Fin.ext
    exact (ZMod.val_natCast_of_lt hx).symm.trans (congrArg ZMod.val he)
  · rintro rfl
    exact ZMod.natCast_zmod_val a

/-- On every initialized input basis state, the physical preparation
has exactly the source character-vector output inside the register,
with zero amplitude outside the valid prefix. -/
theorem cyclic_prepare_matches_tqMat {q n : ℕ} [NeZero q] (h : q ≤ 2^n) (a : ZMod q) :
    cyclicPrepareRun q n (TensorState (Ket (cyclicAddress h a)) (Ket (0 : PrefixIndex n))) =
      cyclicExtendPair q n
        (tqMat (AddChar.zmodAddEquiv (n := q)).toEquiv *ᵥ Ket (a, (0 : ZMod q))) := by
  funext xy
  rw [cyclicPrepareRun, prefix_second_run_tensor, prefix_prepare_word_correct n q
    (Nat.pos_of_ne_zero (NeZero.ne q)) h, cyclic_phase_word_correct, tqMat_mulVec_ket]
  obtain ⟨x,y⟩ := xy
  have hchar (u v : ZMod q) :
      (AddChar.zmodAddEquiv (n := q)).toEquiv u v = ZMod.stdAddChar (u*v) := rfl
  by_cases hx : x.val < q
  · by_cases hy : y.val < q
    · simp only [TensorState, cyclicExtendPair, prefixUniform, hx, hy, and_self, ite_true,
        orbitFourierVec, ZMod.card, hchar, Qatlib.Foundations.PureStateMath.Ket, cyclic_address_eq_iff h x a hx]
      by_cases ha : x = cyclicAddress h a
      · subst x
        have hc : (((cyclicAddress h a).val : ℕ) : ZMod q) = a := ZMod.natCast_zmod_val a
        rw [hc, ite_eq_left rfl]
        ring
      · simp [ha]
    · simp [TensorState, cyclicExtendPair, prefixUniform, hy]
  · have ha : x ≠ cyclicAddress h a := by
      intro he
      subst x
      exact hx a.val_lt
    simp [TensorState, cyclicExtendPair, Qatlib.Foundations.PureStateMath.Ket, ha, hx]

/-- The preparation uses at most the quadratic addressed prefix
word followed by exactly one phase instruction per bit pair. -/
theorem cyclic_prepare_word_bound (q n : ℕ) :
    2*((prefixPrepareWord n q).length + (cyclicPhaseWord n).length) ≤
      n*(n+1) + 2*(n*n) := by
  rw [Nat.mul_add, cyclic_phase_word_length]
  exact Nat.add_le_add_right (prefix_prepare_word_length n q) _

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
