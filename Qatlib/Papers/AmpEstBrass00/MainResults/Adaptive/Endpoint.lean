/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Approximate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp endpoint distinction in the implemented Approx_Count algorithm
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpEstBrass00.MainResults.Appendix
open Qatlib.Foundations.QueryWordCore.Circuit
open BHMTTh17 AmplitudeReadoutRefined

variable {N M k : ℕ}


variable {ε : ℝ} {d : (m : ℕ) → Fin m → ℤ}

theorem fixed_and_original (hN : 0 < N) (S : Finset (Fin N))
    (h : 1 / (3 * (N:ℝ)) < ε) (u : ε ≤ 1) (hd : permissible N d) (b : Bool) :
    let e : 0 < ε := lt_trans (by positivity) h
    let r := approximate hN e u d b
    let L := nextApproxCountScale N S.card ε
    2/3 < probability hN S (relative ε S.card) r ∧
    6 * L ≤ meanQueries hN S r ∧ meanQueries hN S r ≤ 9729384 * L := by
  intro e
  dsimp only
  rw [price,relative_event]
  obtain ⟨ha,hl,hm,hu⟩ := relative_and_cost hN S h u hd b
  exact ⟨ha,hl.trans hm,hu⟩

/-- Approx_Count with the parity correction. All calls use one
ordinary bit oracle, and skipped measurements have no cost. -/
theorem corrected (hN : 0 < N) (S : Finset (Fin N))
    (h : 1 / (3 * (N:ℝ)) < ε) (u : ε ≤ 1) (hd : permissible N d) :
    let e : 0 < ε := lt_trans (by positivity) h
    let r := approximate hN e u d true
    let L := nextApproxCountScale N S.card ε
    2/3 < probability hN S (relative ε S.card) r ∧
    (S.card = 0 ∨ S.card = N → probability hN S (fun x => x = S.card) r = 1) ∧
    6 * L ≤ meanQueries hN S r ∧ meanQueries hN S r ≤ 9729384 * L := by
  intro e
  dsimp only
  obtain ⟨ha,hb⟩ := fixed_and_original hN S h u hd true
  refine ⟨ha,?_,hb⟩
  rw [exact_event_approx]
  exact (theorem18_corrected hN S h u hd).2.2.2.1

/-- The original ceiling rule can fail to recover the exact answer. -/
theorem unaltered (hn : 51984 ≤ N) (hd : permissible N d) :
    let hN : 0 < N := by omega
    let r := approximate (ε:=1/4) hN (by norm_num) (by norm_num) d false
    probability hN univ (fun x => x = N) r ≤ 1 - 1/(7163:ℝ)^2 ∧
      1 - 1/(7163:ℝ)^2 < 1 := by
  intro hN r
  have hh := exact_event_approx hN univ (by norm_num : (0:ℝ) < 1/4) (by norm_num) d false
  rw [card_univ,Fintype.card_fin] at hh
  exact ⟨hh.le.trans (ceiling_failure hn hd),by norm_num⟩

theorem extra_query (hN : 0 < N) (S : Finset (Fin N)) (e : 0 < ε) (u : ε ≤ 1)
    (d : (m : ℕ) → Fin m → ℤ) :
    let base := meanQueries hN S (approximate hN e u d false)
    let repaired := meanQueries hN S (approximate hN e u d true)
    base ≤ repaired ∧ repaired ≤ base + 1 := by
  dsimp only
  rw [price,price]
  refine ⟨average_bound _ (fun r => by exact_mod_cast (one_more e u r).1),?_⟩
  have hh : (law hN S e u).expect (fun r => (cost true r:ℝ)) ≤
      (law hN S e u).expect (fun r => (cost false r:ℝ) + 1) :=
    average_bound _ (fun r => by exact_mod_cast (one_more e u r).2)
  rw [combine,fixed_average] at hh
  exact hh

end Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
