/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse.Discard
public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Variance
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Signed energy in the original sparse tuple model

The energies here retain literal multiplicity. Two appearances of one
spin in a tuple cancel, while the whole tuple was discarded by the
circuit preprocessing. The classical comparison charges at most one
unit of measured clause score per discarded label.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse

open Function Regular
open scoped Classical

variable {V E : Type} {k : ℕ} (T : E → Fin (k+1) → V) (J : E → Bool)

/-- Contribution to the signed energy with every coordinate included. -/
def term (e : E) (x : V → Bool) := spin (J e) * ∏ i, spin (x (T e i))

/-- A literal spin product has unit modulus, also for repeated sites. -/
theorem term_sq (e : E) (x : V → Bool) : term T J e x ^ 2 = 1 := by
  have h (v) : spin v ^ 2 = 1 := by cases v <;> norm_num [spin]
  simp only [term,mul_pow,← Finset.prod_pow,h,Finset.prod_const_one,one_mul]

variable [Fintype E]

/-- Signed unnormalized sum from the original tuples. -/
def energy (x : V → Bool) := ∑ e, term T J e x

variable [DecidableEq V]

/-- Exact equality on every retained clause. -/
theorem term_eq {D : ℕ} {e : E} (h : kept T D e) (x : Blocks V E k → Bool) :
    signedSpin (trim T D) J e x = term T J e (x ∘ Sum.inl) := by
  rw [signedSpin,trim,ite_eq_left h,parity,Finset.prod_map,support,Finset.prod_image h.1.injOn]
  rfl

/-- Pointwise score comparison against the signed sparse objective. -/
theorem compare (D : ℕ) (x : Blocks V E k → Bool) :
    score (trim T D) J x ≤
      (Fintype.card E + energy T J (x ∘ Sum.inl)) / 2 + (discarded T D).card := by
  have h (e : E) : reward (trim T D) J e x ≤
      (1 + term T J e (x ∘ Sum.inl))/2 + (if e ∈ discarded T D then 1 else 0) := by
    by_cases h : kept T D e
    · simp [reward,term_eq T J h,discarded,h]
    · have he : e ∈ discarded T D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [ite_eq_left he]
      have ht := term_sq T J e (x ∘ Sum.inl)
      have hu := (reward_unit (trim T D) J e x).2
      rcases sq_eq_one_iff.mp ht with ht|ht <;> linarith only [ht,hu]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun e _ => h e
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one,Finset.sum_boole,Finset.filter_mem_eq_inter,
    Finset.univ_inter] at hs
  exact hs

variable [Fintype V]

/-- Near-optimal assignments in the energy-per-site convention. -/
def good (θ : ℝ) := Finset.univ.filter fun x => θ * Fintype.card V ≤ energy T J x

/-- The directional score comparison suffices even when the original
objective has repeated coordinates. -/
theorem low (D : ℕ) {θ c : ℝ}
    (h : (Fintype.card E + θ * Fintype.card V) / 2 + (discarded T D).card ≤ c * Fintype.card E)
    (x : Blocks V E k → Bool) (hx : x ∘ Embedding.inl ∉ good T J θ) :
    score (trim T D) J x ≤ c * Fintype.card E := by
  have hl : energy T J (x ∘ Sum.inl) ≤ θ * Fintype.card V :=
    le_of_not_ge fun he => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
  exact (compare T J D x).trans (by linarith only [hl,h])

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Sparse
