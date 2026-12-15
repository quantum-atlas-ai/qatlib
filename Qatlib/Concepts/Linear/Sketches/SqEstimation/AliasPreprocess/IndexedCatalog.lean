/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Sketches.SqEstimation.AliasPreprocess
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Alias preprocessing for indexed catalogs

A supplied catalog stores a label and a natural weight per entry. Preprocessing runs the
public alias RAM on the compact entry index, and each draw reads one label at the resulting
index. Duplicate labels contribute their combined weight. This supports selection from
recorded rows and weighted mixtures even when the ambient index space is large.

The law is exact for a uniform bucket-threshold pair. A length-square SQ adapter
uses weights that are a common positive multiple of the actual squared coordinate norms.
The model charges word instructions for a supplied catalog and accounts for setup
workspace with empty pending stacks. It leaves catalog discovery, conversion to
natural weights, random-bit generation, and bit costs to the caller.
-/

namespace Qatlib.Concepts.SqEstimation.AliasPreprocess

open Qatlib.Concepts.SqEstimation.AliasPreprocess
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators

variable {s n U : ℕ}

/-- Draw a compact index and look up its original label. The table is reused across draws. -/
def indexedDraw (labels : WordArray s (Fin n)) (table : AliasRAM s)
    (p : Fin s × Fin U) : Fin n :=
  wordRead labels (drawOutcome table p.1 p.2)

/-- A batch of indexed RAM draws, returned in draw order. The option records the RAM output
register, which is populated by every draw. -/
def indexedSamples (labels : WordArray s (Fin n)) (table : AliasRAM s)
    (pairs : List (Fin s × Fin U)) : List (Option (Fin n)) :=
  ((ramSamplesAcc pairs table []).1.reverse).map (Option.map (wordRead labels))

/-- Each entry of the batch is the indexed outcome from the original table and that draw's
input pair. In particular, drawing never loses an output or requires another table build. -/
theorem indexed_samples_eq (labels : WordArray s (Fin n)) (table : AliasRAM s)
    (pairs : List (Fin s × Fin U)) :
    indexedSamples labels table pairs = pairs.map (fun p => some (indexedDraw labels table p)) := by
  rw [indexedSamples, (ramSamples_correct pairs table []).1]
  simp [List.map_map, Function.comp_def, indexedDraw]

/-- The weight of all catalog entries with the given label. -/
def catalogWeight (labels : WordArray s (Fin n)) (weights : WordArray s ℕ)
    (k : Fin n) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j => wordRead labels j = k), wordRead weights j

/-- A uniform bucket-threshold pair induces a distribution on the original labels. -/
noncomputable def indexedDrawLaw (labels : WordArray s (Fin n)) (table : AliasRAM s)
    (hs : 0 < s) (hU : 0 < U) : FinDist (Fin n) where
  prob k := ((Finset.univ.filter (fun p : Fin s × Fin U =>
    indexedDraw labels table p = k)).card : ℝ) / ((s * U : ℕ) : ℝ)
  nonneg _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  sum_one := by
    rw [← Finset.sum_div, ← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
    simp [Nat.ne_of_gt hs, Nat.ne_of_gt hU]

/-- With a positive catalog total, the actual indexed draw law has probability equal to the
combined weight of the requested label divided by that total. -/
theorem indexed_draw_law_preprocessed (labels : WordArray s (Fin n))
    (weights : WordArray s ℕ) (scratch : AliasRAM s)
    (hU : 0 < aliasWeightTotal (wordRead weights)) (k : Fin n) :
    (indexedDrawLaw labels (ramPreprocess weights scratch)
      (positive_input_size weights hU) hU).prob k =
      (catalogWeight labels weights k : ℝ) / aliasWeightTotal (wordRead weights) := by
  let table := ramPreprocess weights scratch
  let draw := fun p : Fin s × Fin (aliasWeightTotal (wordRead weights)) =>
    drawOutcome table p.1 p.2
  have hfiber := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Fin s × Fin (aliasWeightTotal (wordRead weights)))))
    (t := Finset.univ.filter (fun j => wordRead labels j = k)) (g := draw)
  have hcount (j : Fin s) :
      (Finset.univ.filter (fun p => draw p = j)).card = s * wordRead weights j := by
    simpa only [ramDraw_refines, Option.some.injEq, draw, table] using
      ramPreprocess_draw_count weights scratch j
  simp only [hcount, ← Finset.mul_sum, Finset.mem_filter, Finset.mem_univ, true_and] at hfiber
  change ((Finset.univ.filter (fun p => wordRead labels (draw p) = k)).card : ℝ) / _ = _
  rw [← hfiber, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt
    (positive_input_size weights hU)))

/-- If aggregate catalog weights are proportional to squared complex coordinate norms,
the indexed sampler implements length-square sampling with the Euclidean normalization. -/
theorem indexed_draw_law_length_square (labels : WordArray s (Fin n))
    (weights : WordArray s ℕ) (scratch : AliasRAM s)
    (hU : 0 < aliasWeightTotal (wordRead weights)) (x : EuclideanSpace ℂ (Fin n))
    (scale : ℝ) (hscale : 0 < scale)
    (hx : ∀ k, (catalogWeight labels weights k : ℝ) = scale * ‖x k‖ ^ 2)
    (k : Fin n) :
    (indexedDrawLaw labels (ramPreprocess weights scratch)
      (positive_input_size weights hU) hU).prob k = ‖x k‖ ^ 2 / ‖x‖ ^ 2 := by
  have hsum : ∑ j, catalogWeight labels weights j = aliasWeightTotal (wordRead weights) := by
    simp only [catalogWeight, aliasWeightTotal, Finset.sum_fiberwise_eq_sum_filter,
      Finset.mem_univ, Finset.filter_true]
  have htotal : (aliasWeightTotal (wordRead weights) : ℝ) = scale * ‖x‖ ^ 2 := by
    rw [← hsum, Nat.cast_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hx j)
  rw [indexed_draw_law_preprocessed, hx, htotal]
  exact mul_div_mul_left _ _ hscale.ne'

/-- The instruction count of the actual initialization and exchange code on the compact index. -/
def catalogSetupInstructions (weights : WordArray s ℕ) (scratch : AliasRAM s) : ℕ :=
  (initFullCode s).length +
    (ramLoopCode (ramInitialize weights scratch).total s (ramInitialize weights scratch).m).length

/-- The setup instruction count is linear in the number of catalog entries with a uniform
constant independent of the ambient index space and the input weights. -/
theorem catalog_setup_instructions_le (weights : WordArray s ℕ) (scratch : AliasRAM s) :
    catalogSetupInstructions weights scratch ≤ 26 * s + 4 :=
  ramPreprocess_instruction_bound weights scratch

/-- Accounting for both catalog arrays, every initialization and exchange prefix starting with
empty pending stacks occupies at most `135 * s + 44` words, including the full setup code. -/
theorem catalog_setup_prefix_words_le (weights : WordArray s ℕ) (scratch : AliasRAM s)
    (hsmall : scratch.small = []) (hlarge : scratch.large = []) (k : ℕ) :
    2 * s + ramWorkspaceWords
      (initRun weights ((initFullCode s).take k) ⟨scratch, 0, 0, 0, false⟩).m
      (catalogSetupInstructions weights scratch) ≤ 135 * s + 44 ∧
    2 * s + ramWorkspaceWords
      (ramRun (ramInitialize weights scratch).total
        ((ramLoopCode (ramInitialize weights scratch).total s
          (ramInitialize weights scratch).m).take k)
        (ramInitialize weights scratch).m)
      (catalogSetupInstructions weights scratch) ≤ 135 * s + 44 := by
  have hi := ramInitialize_prefix_space weights scratch hsmall hlarge k
  have hl := ramLoop_prefix_space weights scratch hsmall hlarge k
  unfold catalogSetupInstructions
  omega

/-- Downstream work consists of the public draw trace, one indexed label read per draw, and
the remaining SQ instructions supplied by the caller, such as point queries. The trace uses
streaming emission, with the batch list serving as the semantic record of outputs. -/
def indexedSqInstructions (table : AliasRAM s) (pairs : List (Fin s × Fin U))
    (other : ℕ) : ℕ :=
  (ramSamplesTrace pairs table).length + pairs.length + other

/-- The indexed accounting charges nine word operations per draw, including
the label lookup, plus a batch terminator and the caller's other SQ work. -/
theorem indexed_sq_instructions_eq (table : AliasRAM s) (pairs : List (Fin s × Fin U))
    (other : ℕ) :
    indexedSqInstructions table pairs other = 9 * pairs.length + 1 + other := by
  unfold indexedSqInstructions
  rw [ramSamples_instruction_count]
  omega

/-- A batch reusing one compact table has a uniform additive setup bound independent of the
ambient label count. -/
theorem catalog_sq_instructions_le (weights : WordArray s ℕ) (scratch : AliasRAM s)
    (pairs : List (Fin s × Fin (aliasWeightTotal (wordRead weights)))) (other : ℕ) :
    catalogSetupInstructions weights scratch +
      indexedSqInstructions (ramPreprocess weights scratch) pairs other ≤
      26 * s + 9 * pairs.length + other + 5 := by
  have h := catalog_setup_instructions_le weights scratch
  rw [indexed_sq_instructions_eq]
  omega

/-- Setup is at most a `1 / (share + 1)` fraction of the combined instruction count exactly
when the downstream batch takes at least `share` times the setup instruction count. -/
theorem catalog_setup_share_iff (weights : WordArray s ℕ) (scratch : AliasRAM s)
    (pairs : List (Fin s × Fin (aliasWeightTotal (wordRead weights)))) (other share : ℕ) :
    (share + 1) * catalogSetupInstructions weights scratch ≤
        catalogSetupInstructions weights scratch +
          indexedSqInstructions (ramPreprocess weights scratch) pairs other ↔
      share * catalogSetupInstructions weights scratch ≤ 9 * pairs.length + 1 + other := by
  rw [Nat.add_mul, Nat.one_mul, indexed_sq_instructions_eq]
  omega

/-- If downstream work reaches the uniform setup bound, setup contributes at most half
the total instruction count, including batches with nonzero point-query work. -/
theorem catalog_sq_instructions_le_twice (weights : WordArray s ℕ) (scratch : AliasRAM s)
    (pairs : List (Fin s × Fin (aliasWeightTotal (wordRead weights)))) (other : ℕ)
    (h : 26 * s + 4 ≤ 9 * pairs.length + 1 + other) :
    catalogSetupInstructions weights scratch +
      indexedSqInstructions (ramPreprocess weights scratch) pairs other ≤
        2 * indexedSqInstructions (ramPreprocess weights scratch) pairs other := by
  have hsetup := catalog_setup_instructions_le weights scratch
  rw [indexed_sq_instructions_eq]
  omega

end Qatlib.Concepts.SqEstimation.AliasPreprocess
