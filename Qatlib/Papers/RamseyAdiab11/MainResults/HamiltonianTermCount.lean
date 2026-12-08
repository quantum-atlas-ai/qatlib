/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RamseyAdiab11.MainResults.QMA.SourceQMA
import Mathlib.Data.Nat.Choose.Bounds
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Ramsey Hamiltonian term count in the register width

[GaitanClark2012], Eq. (6) and the discussion after Definition 2, count the clique and
independent-set projector terms in the Ramsey Hamiltonian. For fixed clique and independent-set
sizes the count is polynomial in the number of edge qubits. The precise bound below uses the
existing term family, with one qubit for each unordered pair of vertices.

[Fixed arXiv edition](https://arxiv.org/abs/1103.1345v3)
-/

set_option autoImplicit false

open Qatlib.Papers.RamseyAdiab11.MainResults.QMA

namespace Qatlib.Papers.RamseyAdiab11.MainResults

/-- For fixed forbidden-subgraph sizes `m,n`, the term count is bounded by a polynomial
of degree `max m n` in the number of edge qubits `N.choose 2`. -/
theorem term_count_le_register_polynomial (N m n : ℕ) :
    termCount (W := Fin N) m n ≤ 2 * (N.choose 2 + 1) ^ max m n := by
  have hwidth : N ≤ N.choose 2 + 1 := by
    cases N with
    | zero => omega
    | succ k =>
      rw [show (2 : ℕ) = (1 : ℕ).succ by rfl, Nat.choose_succ_succ, Nat.choose_one_right]
      omega
  have hbase : 0 < N.choose 2 + 1 := Nat.succ_pos _
  rw [termCount_eq, Fintype.card_fin]
  have hm := (Nat.choose_le_pow N m).trans
    ((Nat.pow_le_pow_left hwidth m).trans (Nat.pow_le_pow_right hbase (le_max_left m n)))
  have hn := (Nat.choose_le_pow N n).trans
    ((Nat.pow_le_pow_left hwidth n).trans (Nat.pow_le_pow_right hbase (le_max_right m n)))
  omega

end Qatlib.Papers.RamseyAdiab11.MainResults
