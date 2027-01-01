/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabPower02.MainResults.Physical.Transcript
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Classical postprocessing and the exact decision procedure of Section 6

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
variable {n : ℕ}

namespace Queries

open Theorem2
variable {F : Finset (Fin n) → ℤ}

/-- Reconstruct the cost from cached answers alone, using only coefficients of size at most three. -/
def recover (t : List (Finset (Fin n) × ℤ)) (I : Finset (Fin n)) : ℤ :=
  entry t ∅ + (∑ S ∈ I.powersetCard 1, mobius (entry t) S) +
    (∑ S ∈ I.powersetCard 2, mobius (entry t) S) +
    (∑ S ∈ I.powersetCard 3, mobius (entry t) S)

/-- Every coefficient used by the decoder only reads addresses already stored. -/
theorem coefficient (F : Finset (Fin n) → ℤ) {S : Finset (Fin n)} (hs : S.card ≤ 3) :
    mobius (entry (ask F (schedule n))) S = mobius F S := by
  unfold mobius
  refine Finset.sum_congr rfl fun T ht => ?_
  have hS : S ∈ lowWeightAssignments n := by simp [lowWeightAssignments, hs]
  rw [entry_ask F (qs := schedule n) (Finset.mem_toList.mpr (low_weight_queries_closed hS ht))]

/-- The sum over a complete degree is recovered without access to the oracle. -/
theorem layer (F : Finset (Fin n) → ℤ) (I : Finset (Fin n)) {k : ℕ} (hk : k ≤ 3) :
    ∑ S ∈ I.powersetCard k, mobius (entry (ask F (schedule n))) S =
      ∑ S ∈ I.powersetCard k, mobius F S := by
  refine Finset.sum_congr rfl fun S hS => coefficient F ?_
  exact (Finset.mem_powersetCard.mp hS).2.trans_le hk

/-- A degree-three subset expansion suffices to recover every assignment from one transcript. -/
theorem decoder (h : ∀ S : Finset (Fin n), 4 ≤ S.card → mobius F S = 0) (I : Finset (Fin n)) :
    recover (ask F (schedule n)) I = F I := by
  have h0 : (∅ : Finset (Fin n)) ∈ schedule n := by simp [schedule, lowWeightAssignments]
  rw [recover, entry_ask F h0, layer F I (by decide : 1 ≤ 3), layer F I (by decide : 2 ≤ 3),
    layer F I le_rfl]
  exact (mobius_truncation_card F h I).symm

/-- Enumerate assignments after the last oracle call. This step may take exponential time. -/
def accepts (t : List (Finset (Fin n) × ℤ)) : Bool :=
  decide (∃ I ∈ (Finset.univ : Finset (Fin n)).powerset, recover t I = 0)

/-- A true decision bit is equivalent to a zero of the supplied cost. -/
theorem accepted (h : ∀ S : Finset (Fin n), 4 ≤ S.card → mobius F S = 0) :
    accepts (ask F (schedule n)) = true ↔ ∃ I, F I = 0 := by
  simp [accepts, decoder h]

/-- Theorem 2 read as a complete query algorithm, followed by local enumeration. -/
theorem three_sat (Φ : Finset (Finset (Literal n))) (hΦ : ∀ c ∈ Φ, c.card ≤ 3) :
    let t := ask (unsatCount Φ) (schedule n)
    t.length = 1 + n + n.choose 2 + n.choose 3 ∧
    (∀ I, recover t I = unsatCount Φ I) ∧
    (accepts t = true ↔ ∃ I, ∀ c ∈ Φ, clauseSat c I = true) := by
  have h := mobius_unsatCount_eq_zero Φ hΦ
  refine ⟨calls _, decoder h, (accepted h).trans ?_⟩
  apply exists_congr
  intro I
  unfold unsatCount
  rw [Finset.sum_eq_zero_iff_of_nonneg (by intros; split <;> norm_num)]
  simp

end Queries

end Qatlib.Papers.AdiabPower02.MainResults.Physical
