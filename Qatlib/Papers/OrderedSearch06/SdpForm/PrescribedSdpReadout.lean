/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.SdpForm.SourceEndpoints

@[expose] public section

/-!
# The prescribed terminal matrix and the exact query word

The real symmetric semidefinite program in [ChildsLandahlParrilo2007],
Eqs. (29)–(33), prescribes the terminal matrix (I/N).
The library's zero-error representation concentrates all terminal trace on the
first basis vector. These endpoints have identical generalized traces. The
source endpoint characterization supplies an exact translation-invariant
query word, and the word constructors give its query and macro counts.

[Fixed source, p. 5](https://arxiv.org/pdf/quant-ph/0608161v1#page=5).
-/

set_option autoImplicit false

open Matrix
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.OrderedSearch06.SdpForm

variable {n k : ℕ} [NeZero n]

/-- The internal exact-readout Gram matrix, with trace concentrated at the first index. -/
def firstIndexGram (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => if i = 0 then 1 else 0

/-- The prescribed terminal matrix (I/N) in Eq. (31). -/
noncomputable def prescribedFinalGram (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (n : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)

omit [NeZero n] in
private theorem prescribed_final_diag :
    prescribedFinalGram n = Matrix.diagonal (fun _ : Fin n => (n : ℂ)⁻¹) := by
  rw [prescribedFinalGram, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  congr 1
  funext i
  simp

/-- Both choices of terminal matrix represent the constant Laurent polynomial one. -/
theorem terminal_gram_traces (j : ℤ) :
    genTrace (prescribedFinalGram n) j = genTrace (firstIndexGram n) j := by
  classical
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [prescribed_final_diag, firstIndexGram, genTrace_diagonal, genTrace_diagonal]
  simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, hn]

/-- The prescribed SDP gives a legal exact invariant query word with exactly (k) phase
queries and (k) interleaved unitary macros. -/
theorem prescribed_sdp_exact_query_readout (h : PaperSDP n k) :
    ∃ U : ℕ → Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ,
      (∀ t ∈ Finset.Icc 1 k, U t ∈ Matrix.unitaryGroup (Fin (2 * n)) ℂ ∧
        tiTranslation n * U t = U t * tiTranslation n) ∧
      QueryCount (tiInvariantQueryWord n k U) = k ∧
      GateCount (tiInvariantQueryWord n k U) = k ∧
      ∀ j : Fin (2 * n), 1 ≤ Complex.normSq
        (Qatlib.Foundations.PureStateMath.Inner (tiPolynomialReadoutVector n k (ospFun n j))
          (Run (PhaseOracle (ospBit n j)) (tiInvariantQueryWord n k U) (Uniform (Fin (2 * n))))) := by
  obtain ⟨U, hU, hread⟩ := (invariant_algorithm_iff_paper_sdp n k).mpr h
  exact ⟨U, hU, (ti_invariant_word_counts n k U).1, (ti_invariant_word_counts n k U).2, hread⟩

end Qatlib.Papers.OrderedSearch06.SdpForm
