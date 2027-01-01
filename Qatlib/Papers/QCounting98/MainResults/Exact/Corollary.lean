/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QCounting98.MainResults.Exact.Uniform
public import Qatlib.Papers.QCounting98.MainResults.Exact.Space

@[expose] public section

/-!
# One encoded exact counter with a single database-independent logarithmic register
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Exact

open Real (pi sqrt)
open Finset
open Qatlib.Papers.QCounting98.MainResults.ActualCounting
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.AmplitudeReadoutRefined
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open scoped Classical

variable {N : ℕ}

open Qatlib.Papers.AmpEstBrass00.MainResults
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

open Qatlib.Papers.AmpEstBrass00.MainResults.Storage

private theorem read_success (hN : 0 < N) (S : Finset (Fin N)) :
    Adaptive.eval hN S 0 (fun v => if v = (S.card : ℤ) then 1 else 0) (tree hN) =
      probability hN S (fun v => v = (S.card : ℤ)) (tree hN) := by
  unfold probability
  congr 1
  funext v
  by_cases h : v = (S.card : ℤ) <;> simp [h]

/-- Corollary 4 on positive inputs. One finite measurement tree and one encoding
serve every oracle of this size. The cost is the expected number of bit queries. -/
theorem corollary4 (hN : 0 < N) :
    outputsFit N (tree hN) ∧ ∃ e : Live N (tree hN) ↪ Reg (wires N),
      ∀ F : Fin N → Bool, 0 < (sourceMarked F).card → 2 * (sourceMarked F).card ≤ N →
        let S := sourceMarked F
        let q := run hN S 1 (fun _ => 0) (tree hN) e
        3 / 4 ≤ run hN S 0 (fun v => if v = (S.card : ℤ) then 1 else 0) (tree hN) e ∧
          15 * sqrt (S.card * (N : ℝ)) ≤ q ∧ q ≤ (160*pi + 291) * sqrt (S.card * (N : ℝ)) := by
  obtain ⟨ho, ⟨e⟩⟩ := binary_space hN
  refine ⟨ho, e, ?_⟩
  intro F hp ht S q
  unfold q S
  rw [simulation, simulation, read_success]
  have hs := tree_success hN F
  have hc := tree_cost hN F
  unfold meanQueries at hc
  rw [hc]
  obtain ⟨h, h'⟩ := positive_counter hN F hp ht
  exact ⟨h.trans_eq hs.symm, h'⟩

/-- Extending to zero marked items changes the scale to `√((t+1)N)`. There is no
external promise detector, free preliminary count or unaccounted branch memory. -/
theorem uniform_counter (hN : 0 < N) :
    outputsFit N (tree hN) ∧ ∃ e : Live N (tree hN) ↪ Reg (wires N),
      ∀ F : Fin N → Bool, 2 * (sourceMarked F).card ≤ N →
        let S := sourceMarked F
        let q := run hN S 1 (fun _ => 0) (tree hN) e
        3 / 4 ≤ run hN S 0 (fun v => if v = (S.card : ℤ) then 1 else 0) (tree hN) e ∧
          queryScale N S.card ≤ q ∧ q ≤ (160*pi + 291) * queryScale N S.card := by
  obtain ⟨ho, ⟨e⟩⟩ := binary_space hN
  refine ⟨ho, e, ?_⟩
  intro F ht S q
  unfold q S
  rw [simulation, simulation, read_success]
  exact tree_uniform hN F ht

/-- On the source's binary domains with at least two addresses the entire register
uses at most four times the address length, plus 48 wires. -/
theorem wires_binary (n : ℕ) (hn : 0 < n) : wires (2^n) ≤ 4*n + 48 := by
  have hh : 1 < 2^n := one_lt_pow₀ (by decide) hn.ne'
  have h : 2 ^ n + 1 < 2 ^ (n+1) := by rw [pow_succ]; omega
  have hl := (Nat.log_lt_of_lt_pow (by omega : (2 : ℕ)^n + 1 ≠ 0) h)
  unfold wires
  omega

end Qatlib.Papers.QCounting98.MainResults.Exact
