/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Fractional.Stop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Failure at multiplier three halves when nonbinary final grids are admitted
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Fractional

open Real (pi sin cos)
open Finset hiding pi
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.CountRel
open Qatlib.Papers.QCounting98.MainResults.Repetition
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix (chance positive_chance exclude)
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

variable {N P : ℕ} {φ a b : ℝ}

/-- The exact integer precision resulting from multiplying the pilot grid
by three halves. These grids are never powers of two. -/
def lastGrid (i : ℕ) := 3*2^(i+1)

/-- All exit precisions are legal positive integers of size at least four. -/
theorem admissible (i : ℕ) :
    4 ≤ lastGrid i ∧ (lastGrid i:ℝ) = (3/2)*(grid i:ℝ) := by
  have hp : 0 < (2:ℕ)^i := by positivity
  unfold lastGrid grid
  rw [pow_succ 2 (i+1), pow_succ 2 i]
  constructor
  · omega
  push_cast
  ring

/-- A single fully specified nonbinary final preparation at every exit. -/
def final (i : ℕ) := fourier (lastGrid i) (by have := (admissible i).1; omega)

/-- Conditional success on the fresh final call at each exit. -/
def last (U : Preparation 4096) (F : Fin 4096 → Bool) (i : ℕ) :=
  chance (sample (final i) U F) (fun z => succeeds (result 4096 z))

/-- Total success over the same stopping histories as `CountRel`. -/
def success (U : Preparation 4096) (F : Fin 4096 → Bool) :=
  ∑' i, stop U F i * last U F i

variable (U : Preparation 4096) (F : Fin 4096 → Bool)

/-- At the likely exit the last-call accuracy event is contained in a
single bad-probability bin. -/
theorem final_at_three (ht : (sourceMarked F).card = 93) : last U F 3 ≤ 73/100 := by
  have hh : 2*(sourceMarked F).card ≤ 4096 := by omega
  let V : Preparation 48 := final 3
  have ha : sin (pi*phase 4096 (sourceMarked F).card)^2 = 93/4096 := by
    rw [phase_probability U.pos hh, ht]
    norm_num
  change chance (sample V U F) (fun z => succeeds (result 4096 z)) ≤ _
  apply le_trans _ (final_mass ha target_upper)
  rw [symmetric_event V U F (by decide) hh _ (fun z => by
    unfold result foldedEstimate
    rw [fold_mirror])]
  have mono (p q : Fin 48 → Prop) (hh : ∀ z, p z → q z) (φ : ℝ) : mass φ p ≤ mass φ q := by
    exact subset_mass _ _ (univ.filter p) (fun z hz => hh z (mem_filter.mp hz).2)
  exact mono _ _ only_two _

/-- The binary-grid restriction matters. Extending the unmodified median
procedure to every multiplier giving integer exit grids is false. The
same proof charges failures in the full unbounded stopping distribution. -/
theorem below (ht : (sourceMarked F).card = 93) :
    HasSum (stop U F) 1 ∧ success U F ≤ 74/100 ∧ (74/100 : ℝ) < 3/4 := by
  have t := termination U F (by omega) (by omega)
  let g := fun i => stop U F i * last U F i
  have hh (i : ℕ) : g i ≤ stop U F i := by
    apply mul_le_of_le_one_right (stop_bounds U F i).1
    have h := positive_chance (sample (final i) U F) (fun z => ¬ succeeds (result 4096 z))
    rw [exclude] at h
    unfold last
    linarith
  have hs : Summable g :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (stop_bounds U F i).1
      (positive_chance _ _)) hh t.summable
  have hb := (t.summable.sub hs).le_tsum 3 (fun i _ => sub_nonneg.mpr (hh i))
  rw [t.summable.tsum_sub hs, t.tsum_eq] at hb
  have hx := mul_le_mul_of_nonneg_left (final_at_three U F ht) (stop_bounds U F 3).1
  refine ⟨t, ?_, by norm_num⟩
  change (∑' i, g i) ≤ _
  change stop U F 3 - stop U F 3 * last U F 3 ≤ 1 - ∑' i, g i at hb
  linarith only [hx,hb,at_three U F ht]

/-- There is a power-of-two database for which this median policy with
the exact integer precision `3P/2` misses the claimed confidence. The
last clock, unlike every pilot and the search register, is nonbinary. -/
theorem witness :
    ∃ G : Fin 4096 → Bool, (sourceMarked G).card = 93 ∧
      HasSum (stop (walsh 12) G) 1 ∧ success (walsh 12) G < 3/4 := by
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq (show 93 ≤ (univ : Finset (Fin 4096)).card by
    rw [card_univ, Fintype.card_fin]
    decide)
  let G : Fin 4096 → Bool := fun i => decide (i ∈ S)
  have he : sourceMarked G = S := by ext; simp [sourceMarked, G]
  have hh := congrArg Finset.card he |>.trans hs
  obtain ⟨h₀,h₁,h₂⟩ := below (walsh 12) G hh
  exact ⟨G, hh, h₀, h₁.trans_lt h₂⟩

end Qatlib.Papers.QCounting98.MainResults.Fractional
