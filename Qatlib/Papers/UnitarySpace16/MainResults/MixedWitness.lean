/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Removing a witness by taking a normalized trace

For the positive semidefinite acceptance effect in [UnitarySpace16], Theorem 35,
the trace against the maximally mixed state is the mean of its eigenvalues.
The spectral completeness and soundness promises imply the paper's exact
probability thresholds. The preparation and space cost of a purification are separate.

See [Fefferman and Lin, arXiv:1604.01384v2](https://arxiv.org/abs/1604.01384v2).
-/

public section

set_option autoImplicit false

namespace Qatlib.Papers.UnitarySpace16.MainResults

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Acceptance of an effect `Q` on the maximally mixed state of its witness register. -/
@[expose] noncomputable def mixedWitnessAcceptance (Q : Matrix ι ι ℂ) : ℝ :=
  (Q * ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ))).trace.re

omit [Nonempty ι] in
/-- The mixed witness averages the whole acceptance spectrum, counting multiplicities. -/
theorem mixed_witness_acceptance_eq_mean {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) :
    mixedWitnessAcceptance Q = (∑ i, hQ.eigenvalues i) / Fintype.card ι := by
  have hre : ∀ z : ℂ, z.re = RCLike.re z := fun _ => rfl
  rw [mixedWitnessAcceptance, Matrix.mul_smul, mul_one, Matrix.trace_smul,
    hQ.trace_eq_sum_eigenvalues, smul_eq_mul, ← RCLike.ofReal_sum,
    ← RCLike.ofReal_natCast, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
    hre, RCLike.ofReal_re, div_eq_mul_inv]
  ring

/-- For a witness register of dimension `d`, a positive effect with an eigenvalue
at least `1 - 1/(4d)` accepts the mixed witness with probability at least `3/(4d)`.
If every eigenvalue is at most `1/(4d)`, acceptance is at most `1/(4d)`. -/
theorem mixed_witness_thresholds {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) :
    let d : ℝ := Fintype.card ι
    ((∃ i, 1 - 1 / (4 * d) ≤ hQ.isHermitian.eigenvalues i) →
      3 / (4 * d) ≤ mixedWitnessAcceptance Q) ∧
    ((∀ i, hQ.isHermitian.eigenvalues i ≤ 1 / (4 * d)) →
      mixedWitnessAcceptance Q ≤ 1 / (4 * d)) := by
  dsimp only
  rw [mixed_witness_acceptance_eq_mean hQ.isHermitian]
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 1 ≤ d := by
    show (1 : ℝ) ≤ (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos (α := ι)
  have hdpos : 0 < d := by linarith
  constructor
  · rintro ⟨i, hi⟩
    have htrace := Finset.single_le_sum (f := hQ.isHermitian.eigenvalues)
      (fun j _ ↦ hQ.eigenvalues_nonneg j) (Finset.mem_univ i)
    have hquarter : 1 / (4 * d) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc
      3 / (4 * d) = (3 / 4) / d := by ring
      _ ≤ _ := (div_le_div_iff_of_pos_right hdpos).2 (by linarith)
  · intro h
    apply (div_le_iff₀ hdpos).2
    calc
      ∑ i, hQ.isHermitian.eigenvalues i ≤ ∑ _i : ι, (1 / (4 * d) : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ h i
      _ = (1 / (4 * d)) * d := by simp [d, mul_comm]

end Qatlib.Papers.UnitarySpace16.MainResults
