/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockLegalBlocks
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeHistory

@[expose] public section

/-!
# The initial and final ground states of the legal-clock restriction

[AharonovEtAl2007Adiabatic], Lemma 3.12, printed p. 16, identifies
the normalized ground vectors of the initial and final legal-clock
Hamiltonians with the initial and final physical history vectors.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The legal coordinate of the initial input embeds into the initial history vector. -/
theorem legal_embedding_initial {n L : ℕ} (gates : GateSeq n) :
    legalClockEmbed n L *ᵥ basisKet ((fun _ => 0), 0) = gamma (L := L) gates 0 := by
  change legalClockEmbed n L *ᵥ basisKet ((fun _ => 0), 0) =
    gamma (L := L) gates ⟨0, Nat.zero_lt_succ L⟩
  rw [gamma_zero n L gates]
  funext p
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single ((fun _ => 0), 0)]
  · have hclock : legalClock L 0 = fun _ => 0 := by
      funext i
      simp [legalClock]
    simp [legalClockEmbed, legalClockCoord, hclock, basisKet, zeroTotal]
  · intro q _ hq
    simp [basisKet, hq]
  · simp

/-- At both endpoints of Lemma 3.12, the legal restriction has the stated
normalized physical history ground vector under the legal inclusion. -/
theorem source_legal_ground_endpoints {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) :
    let V := legalClockEmbed n L
    let ξ₀ : Vector (LegalClockBasis n L) := basisKet ((fun _ => 0), 0)
    let ξ₁ := Vᴴ *ᵥ historyState gates
    IsGroundVector (legalPath hL gates 0) ξ₀ ∧ V *ᵥ ξ₀ = gamma (L := L) gates 0 ∧
      IsGroundVector (legalPath hL gates 1) ξ₁ ∧ V *ᵥ ξ₁ = historyState gates := by
  intro V ξ₀ ξ₁
  have hV : Vᴴ * V = 1 := legal_clock_embed_isometry n L
  have hE : V *ᵥ ξ₀ = gamma (L := L) gates 0 := legal_embedding_initial gates
  have hInit : sourcePath n L hL gates 0 = Hinit n L hL := by
    unfold sourcePath Hamiltonian.path Hamiltonian.add Hamiltonian.realSmul
    simp
  have hg : IsGroundVector (Hinit n L hL) (gamma (L := L) gates 0) :=
    gamma0_isGroundVector n L hL gates
  refine ⟨⟨normSq_basisKet _, ?_⟩, hE, source_legal_history_ground hL gates,
    legal_embedding_history gates⟩
  intro v hv
  change rayleigh (restrict V (sourcePath n L hL gates 0) hV).mat ξ₀ ≤
    rayleigh (restrict V (sourcePath n L hL gates 0) hV).mat v
  rw [rayleigh_isometry V hV, rayleigh_isometry V hV, hInit, hE]
  exact hg.2 _ ((normSq_isometry V hV v).trans hv)

end Qatlib.Papers.AdiabEquiv04.MainResults
