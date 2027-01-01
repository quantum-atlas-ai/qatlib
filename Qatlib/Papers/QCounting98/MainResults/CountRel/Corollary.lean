/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.CountRel.Success
public import Qatlib.Papers.QCounting98.MainResults.CountRel.Expected

@[expose] public section

/-!
# Corollary 3 on every positive count in the source promise
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.CountRel

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.Count
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Papers.QCounting98.MainResults.Frequency
open Qatlib.Papers.QCounting98.MainResults.Repetition
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

variable {N t c : ℕ}

/-- The source complexity scale with the binary integer logarithm. Neither `t`
nor this scale appears in the control sequence. -/
def benchmark (N t c : ℕ) : ℝ :=
  ((c + Nat.log 2 (Nat.log 2 N) : ℕ) : ℝ) * scale N t

/-- Uniform two-sided constants in the paper's expected-order statement. -/
theorem query_order (hc : 1 ≤ c) (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (F : Fin N → Bool) (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ N) :
    benchmark N (sourceMarked F).card c / 2 ≤ expected V U F ∧
      expected V U F ≤ 24000000 * benchmark N (sourceMarked F).card c := by
  obtain ⟨h₁, h₂⟩ := expected_bounds V U F hp ht
  have hs := (scale_positive hp ht).le
  have h := batch_size N
  have hl : ((c + Nat.log 2 (Nat.log 2 N) : ℕ) : ℝ) ≤
      ((2 * pairs N + 1 + c : ℕ) : ℝ) := by
    exact_mod_cast (by omega : c + Nat.log 2 (Nat.log 2 N) ≤ 2 * pairs N + 1 + c)
  have hu : 48 * ((2 * (2 * pairs N + 1) + c : ℕ) : ℝ) ≤
      24000000 * ((c + Nat.log 2 (Nat.log 2 N) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 48 * (2 * (2 * pairs N + 1) + c) ≤
      24000000 * (c + Nat.log 2 (Nat.log 2 N)))
  unfold benchmark
  exact ⟨le_trans (by linarith only [mul_le_mul_of_nonneg_right hl hs]) h₁,
    h₂.trans (by linarith only [mul_le_mul_of_nonneg_right hu hs])⟩

/-- With a positive marked count, the literal loop terminates almost surely, returns
a strict relative estimate with probability at least three quarters, and has the
announced unconditional expected query order. The final grid is precisely `cP`. -/
theorem corollary3 (hc : 1 ≤ c) (V : ∀ i, Preparation (c * grid i)) (U : Preparation N)
    (F : Fin N → Bool) (hp : 0 < (sourceMarked F).card) (ht : 2 * (sourceMarked F).card ≤ N) :
    HasSum (stop U F) 1 ∧ output V U F (fun _ => True) = 1 ∧
      3 / 4 ≤ output V U F (fun x => |x - (sourceMarked F).card| <
        ((sourceMarked F).card : ℝ) / c) ∧
      benchmark N (sourceMarked F).card c / 2 ≤ expected V U F ∧
      expected V U F ≤ 24000000 * benchmark N (sourceMarked F).card c :=
  ⟨termination U F hp ht, output_one V U F hp ht, success hc V U F hp ht,
    query_order hc V U F hp ht⟩

/-- The power-of-two version needs no supplied preparation gates. The control sequence
depends only on the known bit lengths and previously measured labels. -/
theorem binary_corollary3 (n d : ℕ) (F : Fin (2^n) → Bool) (hp : 0 < (sourceMarked F).card)
    (ht : 2 * (sourceMarked F).card ≤ 2^n) :
    HasSum (stop (walsh n) F) 1 ∧
      3 / 4 ≤ output (finalWalsh d) (walsh n) F
        (fun x => |x - (sourceMarked F).card| < ((sourceMarked F).card : ℝ) / (2^d : ℕ)) ∧
      benchmark (2^n) (sourceMarked F).card (2^d) / 2 ≤ expected (finalWalsh d) (walsh n) F ∧
      expected (finalWalsh d) (walsh n) F ≤
        24000000 * benchmark (2^n) (sourceMarked F).card (2^d) := by
  obtain ⟨h, _, g⟩ := corollary3 (by positivity : 0 < (2 : ℕ)^d) (finalWalsh d) (walsh n) F hp ht
  exact ⟨h, g⟩

end Qatlib.Papers.QCounting98.MainResults.CountRel
