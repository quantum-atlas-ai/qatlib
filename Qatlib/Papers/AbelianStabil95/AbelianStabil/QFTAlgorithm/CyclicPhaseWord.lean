/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.PrefixGates
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.RecordExtract.NonabelianSieve
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

/-!
# Controlled phases for the cyclic Fourier interaction

[Kitaev1995], Section 5, p. 21. Apply a two-qubit diagonal phase
for each pair of binary positions in the two registers. The
word is defined for a fixed classical modulus and preserves
coherence for arbitrary superpositions of both data registers.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- The positional contribution of a bit in a binary computational basis index. -/
def prefixBitWeight {n : ℕ} (x : PrefixIndex n) (i : Fin n) : ℕ :=
  if x.val/2^i.val % 2 = 1 then 2^i.val else 0

/-- The positional contributions recover the whole binary index. -/
theorem prefix_sum_bit_weights {n : ℕ} (x : PrefixIndex n) :
    ∑ i, prefixBitWeight x i = x.val :=
  Qatlib.Concepts.HspRecovery.RecordExtract.sum_bits_eq x.val n x.isLt

/-- One phase exponent is the positional product of the selected two bits. -/
def cyclicPhaseExponent {n : ℕ} (q : ℕ) (ij : Fin n × Fin n)
    (xy : PrefixIndex n × PrefixIndex n) : ZMod q :=
  ((prefixBitWeight xy.1 ij.1 * prefixBitWeight xy.2 ij.2 : ℕ) : ZMod q)

/-- The diagonal gate whose only possibly nontrivial entry pattern
is when the two addressed bits are both one. -/
def cyclicPairPhase {n : ℕ} (q : ℕ) [NeZero q] (ij : Fin n × Fin n) :
    Matrix (PrefixIndex n × PrefixIndex n) (PrefixIndex n × PrefixIndex n) ℂ :=
  Matrix.diagonal fun xy => ZMod.stdAddChar (cyclicPhaseExponent q ij xy)

/-- Each two-qubit conditional phase is unitary on the entire register. -/
theorem cyclic_pair_phase_unitary {n : ℕ} (q : ℕ) [NeZero q] (ij : Fin n × Fin n) :
    cyclicPairPhase q ij ∈ Matrix.unitaryGroup (PrefixIndex n × PrefixIndex n) ℂ :=
  diagonal_mem_unitaryGroup _ fun xy =>
    (ZMod.stdAddChar : AddChar (ZMod q) ℂ).norm_apply (cyclicPhaseExponent q ij xy)

/-- List all pairs of binary positions, each exactly once. -/
def cyclicPhaseWord (n : ℕ) : List (Fin n × Fin n) :=
  List.ofFn (finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).symm

/-- Exactly one controlled phase is used for each pair of positions. -/
theorem cyclic_phase_word_length (n : ℕ) : (cyclicPhaseWord n).length = n*n := by
  simp [cyclicPhaseWord]

/-- Execute the two-register controlled phase matrices in the specified order. -/
def cyclicPhaseRun {n : ℕ} (q : ℕ) [NeZero q] :
    List (Fin n × Fin n) → QState (PrefixIndex n × PrefixIndex n) →
      QState (PrefixIndex n × PrefixIndex n)
  | [], v => v
  | ij :: rest, v => cyclicPhaseRun q rest (cyclicPairPhase q ij *ᵥ v)

/-- The phase exponents of the actual gate list add as residue classes. -/
theorem cyclic_phase_run_exponents {n : ℕ} (q : ℕ) [NeZero q] (gs : List (Fin n × Fin n))
    (v : QState (PrefixIndex n × PrefixIndex n)) (xy : PrefixIndex n × PrefixIndex n) :
    cyclicPhaseRun q gs v xy = ZMod.stdAddChar ((gs.map (fun ij => cyclicPhaseExponent q ij xy)).sum) *
      v xy := by
  induction gs generalizing v with
  | nil => simp [cyclicPhaseRun]
  | cons ij gs ih =>
    simp only [cyclicPhaseRun, ih, cyclicPairPhase, Matrix.mulVec_diagonal,
      List.map_cons, List.sum_cons, AddChar.map_add_eq_mul]
    ring

/-- Summing the exponents over all binary positions gives the
product of the two register values in the Fourier phase. -/
private theorem cyclic_phase_total_exponent {n : ℕ} (q : ℕ)
    (xy : PrefixIndex n × PrefixIndex n) :
    ((cyclicPhaseWord n).map (fun ij => cyclicPhaseExponent q ij xy)).sum =
      (xy.1.val : ZMod q) * (xy.2.val : ZMod q) := by
  let e : Fin n × Fin n ≃ Fin (n*n) := finProdFinEquiv
  let f : Fin n × Fin n → ℕ := fun ij =>
    prefixBitWeight xy.1 ij.1 * prefixBitWeight xy.2 ij.2
  have h : (∑ i, f (e.symm i)) = xy.1.val * xy.2.val := by
    have he : (∑ ij, f ij) = ∑ i, f (e.symm i) :=
      Fintype.sum_equiv e _ _ (fun ij => by simp)
    rw [← he, Fintype.sum_prod_type]
    change (∑ i, ∑ j, prefixBitWeight xy.1 i * prefixBitWeight xy.2 j) = _
    rw [← Finset.sum_mul_sum, prefix_sum_bit_weights, prefix_sum_bit_weights]
  have hc := congrArg (fun x : ℕ => (x : ZMod q)) h
  push_cast at hc
  change ((List.ofFn e.symm).map (fun ij => ((f ij : ℕ) : ZMod q))).sum = _
  rw [List.map_ofFn, List.sum_ofFn]
  exact hc

/-- The actual quadratic word implements precisely the source's
two-register character interaction on every amplitude. -/
theorem cyclic_phase_word_correct {n : ℕ} (q : ℕ) [NeZero q]
    (v : QState (PrefixIndex n × PrefixIndex n)) (xy : PrefixIndex n × PrefixIndex n) :
    cyclicPhaseRun q (cyclicPhaseWord n) v xy =
      ZMod.stdAddChar ((xy.1.val : ZMod q) * (xy.2.val : ZMod q)) * v xy := by
  rw [cyclic_phase_run_exponents, cyclic_phase_total_exponent]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
