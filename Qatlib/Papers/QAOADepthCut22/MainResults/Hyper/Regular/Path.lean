/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular.Overlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From coupled overlap gaps to a measured obstruction

The path has L steps. At each step at most ρ times the number of
sites have their clause labels edited. The first and last instances
are assumed to have only small overlaps between qualifying pairs.
This endpoint condition is separate from the coupled overlap gap.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular

open Circuit

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {p k D L : ℕ} {a b c ρ : ℝ}

/-- A geometric edit condition including both signs and sites.
The edit budget is measured relative to the number of vertices. -/
def close (H H' : E → Finset V) (J J' : E → Bool) (ρ : ℝ) : Prop :=
  ∃ C : Finset E, (∀ e ∉ C, H e = H' e ∧ J e = J' e) ∧
    (C.card : ℝ) ≤ ρ * Fintype.card V

/-- Geometric hypotheses on one path, indexed from zero through L.
The clauses are labelled on a common vertex and edge set. The
interval is avoided by every qualifying pair on the anchor and
a path instance. At the last instance all such pairs are far. -/
structure Barrier (H : ℕ → E → Finset V) (J : ℕ → E → Bool)
    (k D L : ℕ) (ρ a b c : ℝ) : Prop where
  /-- Common arity, with q = k+1. -/
  arity : ∀ i ≤ L, uniform (H i) k
  /-- Common degree D+1. -/
  degree : ∀ i ≤ L, regular (H i) D
  /-- The path is traversed by small edits. -/
  step : ∀ i < L, close (H i) (H (i+1)) (J i) (J (i+1)) ρ
  /-- Coupled overlap gap at each noninitial point. -/
  avoid : ∀ i < L, gap (high (H 0) (J 0) c) (high (H (i+1)) (J (i+1)) c) a b
  /-- Extra endpoint condition, concerning only classical outputs. -/
  terminal : ∀ x ∈ high (H 0) (J 0) c, ∀ y ∈ high (H L) (J L) c, overlap x y ≤ a

variable [DecidableEq E] [Nonempty V]
variable {H : ℕ → E → Finset V} {J : ℕ → E → Bool}
variable (β γ : Fin p → ℝ)

/-- Counting both old and new cones, a changed label contributes
at most four times one cone volume to the overlap numerator. -/
theorem overlap_budget {A A' : E → Finset V} (hu : uniform A k) (hd : regular A D)
    (hu' : uniform A' k) (hd' : regular A' D)
    (h : 4 * ρ * (↑(((k+1)*(D+1))^p * (k+1)) : ℝ) ≤ b - a)
    {C : Finset E} (he : (C.card : ℝ) ≤ ρ * Fintype.card V) :
    2 * ((affected A A' p C).card : ℝ) / Fintype.card V ≤ b - a := by
  let M := ((k+1)*(D+1))^p * (k+1)
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : ((affected A A' p C).card : ℝ) ≤ 2 * (C.card * (M : ℝ)) := by
    exact_mod_cast affected_card hu hd hu' hd' p C
  apply (div_le_iff₀ hn).mpr
  calc
    _ ≤ 2 * (2 * (C.card * (M : ℝ))) := mul_le_mul_of_nonneg_left hc (by norm_num)
    _ ≤ 2 * (2 * (ρ * Fintype.card V * (M : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)) (by norm_num)) (by norm_num)
    _ = 4 * ρ * (M : ℝ) * Fintype.card V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hn.le

/-- At least one unit of total Born mass falls short across the
grid. The proof transports compatible events, never equating
independent measurements of even the same instance. -/
theorem path_loss (B : Barrier H J k D L ρ a b c) (hab : a < b) (hb : b < 1)
    (hstep : 4 * ρ * (↑(((k+1)*(D+1))^p * (k+1)) : ℝ) ≤ b - a) :
    1 ≤ ∑ i ∈ Finset.range (L+1), ∑ x ∈ (high (H i) (J i) c)ᶜ,
      probability β γ (cost (H i) (J i) D) x := by
  let A i := high (H i) (J i) c
  let P i := probability β γ (cost (H i) (J i) D)
  let R i := ∑ x ∈ linked (A 0) (A i) b, P i x
  let F i := ∑ x ∈ (A i)ᶜ, P i x
  have h₀ : R 0 + F 0 = 1 := by
    unfold R F
    rw [linked_start _ hb,Finset.sum_add_sum_compl]
    exact probability_total _ _ _
  have hL : R L = 0 := by
    unfold R
    rw [linked_end _ _ hab.le B.terminal,Finset.sum_empty]
  have hnext (i) (hi : i < L) : R i ≤ R (i+1) + F (i+1) := by
    obtain ⟨C,he,hc⟩ := B.step i hi
    have hbud := overlap_budget (B.arity i hi.le)
      (B.degree i hi.le) (B.arity _ hi) (B.degree _ hi) hstep hc
    exact transmit (P i) (P (i+1)) (probability_nonneg _ _ _) (probability_nonneg _ _ _)
      (A 0) (A i) (A (i+1)) _ (B.avoid i hi) hbud
      (exterior_mass β γ D _ _ _ _ C he)
  have hprefix (j : ℕ) (hj : j ≤ L) : 1 ≤ R j + ∑ i ∈ Finset.range (j+1), F i := by
    induction j with
    | zero => simpa using h₀.ge
    | succ j ih =>
      rw [Finset.sum_range_succ]
      linarith [ih (by omega),hnext j hj]
  have hfinal := hprefix L le_rfl
  rw [hL,zero_add] at hfinal
  exact hfinal

/-- For a sufficiently large instance, a fixed positive margin
above the gap threshold is impossible in at least one expected
fraction. There are L+1 samples, including the anchor. -/
theorem some_small_mean [Nonempty E]
    (B : Barrier H J k D L ρ a b c) (hab : a < b) (hb : b < 1)
    (hstep : 4 * ρ * (↑(((k+1)*(D+1))^p * (k+1)) : ℝ) ≤ b - a)
    {δ : ℝ} (hδ : 0 < δ)
    (hsize : (↑(((k+1)*(D+1))^(p+p+1)) : ℝ) <
      (1 / (L+1:ℕ)) * δ^2 * Fintype.card E) :
    ∃ i ≤ L, fraction (H i) (J i) D β γ < c + δ := by
  by_contra! h
  have hl := path_loss β γ B hab hb hstep
  have hf (i) (hi : i ∈ Finset.range (L+1)) :
      ∑ x ∈ (high (H i) (J i) c)ᶜ, probability β γ (cost (H i) (J i) D) x <
        (1:ℝ) / (L+1:ℕ) := by
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact lower_tail (J i) β γ (B.arity i hi') (B.degree i hi') hδ (h i hi') hsize
  have hs := hl.trans_lt (Finset.sum_lt_sum_of_nonempty
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero L)) hf)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one_div,
    div_self (by positivity)] at hs
  exact lt_irrefl _ hs

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Regular
