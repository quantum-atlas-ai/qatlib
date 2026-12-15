/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Math.Combinatorics.FiniteCounts.SubsetIncidence.UniformPermutation
import Mathlib.Tactic

/-!
# One fresh guess in the padding argument

[Hastings2021AdiabNoSign], §2.1, pads the original basis and uniformly relabels
it. Fix a transcript, its exposed set, the next unexplored address, and the still
hidden active labels. If the remaining bijection is uniform, the probability of
an active hit is exactly the remaining active fraction. Applying this fact to an
adaptive algorithm requires establishing this conditional uniform law.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.AdiabNoSign20.MainResults

open Qatlib.Foundations.FiniteCounts.SubsetIncidence

/-- Exact one-guess risk under a uniform permutation of the remaining labels. -/
theorem remaining_active_fraction {V : Type} [Fintype V] [DecidableEq V] (seen : Finset V)
    (address : {v : V // v ∉ seen}) (active : Finset {v : V // v ∉ seen}) :
    let R := {v : V // v ∉ seen}
    (Nat.card {π : Equiv.Perm R // π address ∈ active} : ℝ) / Nat.card (Equiv.Perm R) =
      (active.card : ℝ) / (Fintype.card V - (seen.card : ℝ)) := by
  classical
  have h := uniform_permutation_hit_fraction address active
  have hc : Fintype.card {v : V // v ∉ seen} = Fintype.card V - seen.card := by
    rw [Fintype.card_subtype_compl]
    simp
  dsimp only
  rw [h,hc,Nat.cast_sub (Finset.card_le_univ seen)]

/-- The lifted labels (active label, N-bit tag) have exactly the cardinality used
in the finite-label construction of §2.2. -/
theorem padded_basis_count {V : Type} [Fintype V] (N : ℕ) :
    Fintype.card (V × (Fin N → Bool)) = Fintype.card V * 2^N := by simp

end Qatlib.Papers.AdiabNoSign20.MainResults
