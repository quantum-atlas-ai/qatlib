/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Choice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A regular-tree bound from two-instance sparse geometry

Only the conditional error bounds of the two-instance tests are supplied
externally. Every structural bound on the processed circuit follows from
the exact uniform tuple and sign laws.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Sampling

/-- Ratio of the number of sites to the number of sparse clauses. -/
def spare (k t : ℕ) : ℝ := ((k:ℝ)+1) / (t:ℝ)^4

/-- Score cutoff after allowing for discarded clauses. -/
def floorScore (k t : ℕ) (θ : ℝ) := 1/2 + (θ/2 + 2*(t:ℝ) + 1) * spare k t

/-- Upper bound with a further two units of slack in site units. -/
def ceiling (k t : ℕ) (θ : ℝ) := floorScore k t θ + 2 * spare k t

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  {k t p L m : ℕ} {a b θ : ℝ}

omit [Nonempty V] [DecidableEq V] in
/-- The three sparse error terms are all in units of original sites. -/
theorem spare_identity (ht : 0 < t) (hm : L*m * (k+1) = t^4 * Fintype.card V) :
    spare k t * (↑(L*m:ℕ) : ℝ) = Fintype.card V := by
  unfold spare
  have he : (↑(L*m:ℕ):ℝ) * ((k:ℝ)+1) = (t:ℝ)^4 * Fintype.card V := by
    exact_mod_cast hm
  rw [div_mul_eq_mul_div,mul_comm,he,mul_div_cancel_left₀ _ (by positivity)]

/-- Finite obstruction at arbitrary angles. The ordinary sparse edges
can be repeated and need not have equal incident site degrees. -/
theorem finite [NeZero k] [NeZero L] [NeZero m]
    (ht : 0 < t) (hab : a < b) (hb : b < 1)
    (hn : radius k (cutoff t) p * k ≤ Fintype.card V)
    (hm : L*m * (k+1) = t^4 * Fintype.card V)
    (htyp : allowance k t p ≤ Fintype.card V * tolerance L)
    (hg : conditional V k L m a b θ)
    (hs : (load k (cutoff t) p : ℝ) * m ≤ (b-a) * Fintype.card V)
    (hc : ceiling k t θ ≤ 1)
    (hsize : (↑(((k+1)*(cutoff t+1))^(p+p+1)) : ℝ) <
      (1 / (L+1:ℕ)) * spare k t ^ 2 * (↑(L*m:ℕ) : ℝ))
    (β γ : Fin p → ℝ) :
    target k (cutoff t) (finiteValue k β γ (cutoff t)).re < ceiling k t θ := by
  obtain ⟨z,hz⟩ := choice hn hm htyp hg
  let T i := rows (point z i)
  let J i := marks (point z i)
  have ht' := cutoff_pos ht
  have he : spare k t * Fintype.card (Edge L m) = Fintype.card V := by
    rw [Fintype.card_fin]
    exact spare_identity ht hm
  have hm' : Fintype.card (Edge L m) * (k+1) = t^4 * Fintype.card V := by
    rwa [Fintype.card_fin]
  refine threshold (T := T) (J := J) (L := L) (θ := θ) (c := floorScore k t θ)
    (δ := spare k t) ht' hab hb ?_ ?_ ?_ ?_ (by unfold spare; positivity) hc ?_ ?_ β γ
  · intro i hi
    obtain ⟨C,hC,hm⟩ := point_step z hi
    exact ⟨C,hC,by rw [hm];exact hs⟩
  · exact fun i hi => (hz (i+1) hi).2.1
  · exact (hz L le_rfl).2.2 rfl
  · intro i hi
    have h := typical_discards (T i) ht hm' (hz i hi).1
    unfold floorScore
    rw [add_mul,mul_assoc,he]
    linarith only [h]
  · intro i hi
    rw [he]
    exact Nat.cast_le.mpr (typical_faults _ (hz i hi).1)
  · rwa [Fintype.card_fin]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
