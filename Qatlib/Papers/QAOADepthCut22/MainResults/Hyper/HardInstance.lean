/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Signing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One hard signing on any regular uniform hypergraph

Choosing the moment parameter optimally gives an explicit additive
bound of order √(q/(D+1)). No asymptotic random-instance estimate
is used in this comparison.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper

variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq V]
variable {H : E → Finset V} {k D : ℕ}

/-- Additive margin in the comparison bound. -/
def margin (k D : ℕ) : ℝ :=
  Real.sqrt (((k:ℝ)+1) * Real.log 2 / (2 * ((D:ℝ)+1)))

/-- The margin is positive even at degree one. -/
theorem margin_pos (k D : ℕ) : 0 < margin k D := by
  have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold margin
  positivity

/-- Incidence count as a real identity, without rounding. -/
theorem incidence_count (hu : uniform H k) (hd : regular H D) :
    (Fintype.card E : ℝ) * ((k:ℝ)+1) = (Fintype.card V : ℝ) * ((D:ℝ)+1) := by
  have he : (∑ e, ∑ v : V, if v ∈ H e then 1 else 0 : ℕ) =
      ∑ v : V, ∑ e, if v ∈ H e then 1 else 0 := Finset.sum_comm
  have hv (v : V) : (∑ e, if v ∈ H e then 1 else 0 : ℕ) = D+1 := by
    rw [← hd v]
    simp [starAt]
  have hw (e : E) : (∑ v, if v ∈ H e then 1 else 0 : ℕ) = k+1 := by
    rw [← hu e]
    simp
  simp only [hw,hv,Finset.sum_const,Finset.card_univ,smul_eq_mul] at he
  exact_mod_cast he

/-- For the same incidence sets, some signing limits every classical
assignment, hence every probability distribution on assignments. -/
theorem hard_signing (hu : uniform H k) (hd : regular H D) :
    ∃ J, ∀ x, score H J x ≤ (1/2 + margin k D) * Fintype.card E := by
  let a := margin k D
  have ha : 0 < a := margin_pos k D
  have he : Fintype.card V * Real.log 2 = 2 * Fintype.card E * a^2 := by
    have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    unfold a margin
    rw [Real.sq_sqrt (by positivity)]
    have h := incidence_count hu hd
    field_simp
    exact h.symm
  obtain ⟨J,hJ⟩ := signing H (2*a)
  refine ⟨J,fun x => ?_⟩
  have hx := hJ x
  rw [he] at hx
  rw [signed_score]
  change _ ≤ (1/2 + a) * _
  apply le_of_mul_le_mul_left _ ha
  linarith only [hx]

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper
