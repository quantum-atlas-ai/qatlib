/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime.Follow
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A projection test and the physical success probability
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime

open Real

open Annealing Coherent Tunneling Matrix Finset Triple Detuning Filter
open LinearEvolution WeightSector
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open scoped Matrix.Norms.L2Operator Topology

variable {n q k : ℕ} {s t u v T ε θ φ : ℝ}

/-- Uniform leakage tolerance for the exact projector used in the necessary bound. -/
def Tracks (q n : ℕ) (T ε : ℝ) :=
  ∀ t ∈ Set.Icc (0:ℝ) T, ‖projector q n (t/T) (elapsed q n T t)-elapsed q n T t‖ ≤ ε

/-- Probability of returning the unique minimizing string at time T. -/
def success (q n : ℕ) (T : ℝ) := ‖elapsed q n T T (fun _ => false)‖^2

/-- The same projected vector witnesses tracking in the full ground eigenspace. -/
theorem Tracks.follows (h : Tracks q n T ε) : Follows q n T ε := by
  intro t ht
  exact ⟨_,projected q n (t/T) (elapsed q n T t),(norm_sub_rev _ _).trans_le (h t ht)⟩

/-- The error criterion for the entire run also controls the actual
computational-basis measurement at its end. -/
theorem Tracks.reads (hq : 3 ≤ q) (hn : 4 ≤ n) (hT : 0 < T) (h : Tracks q n T ε) :
    success q n T ∈ Set.Icc (1-ε^2) 1 := by
  obtain ⟨v,hv,he⟩ := h.follows T (Set.right_mem_Icc.mpr hT.le)
  rw [div_self hT.ne'] at hv
  exact Runtime.readout hq hn ((Triple.execution q n hT).2.2.2 T) hv he

/-- Uniform success and readout hold for any physical runtime that
meets the affine adiabatic bound with the actual full-space gap. -/
theorem tracks_and_reads (hq : 3 ≤ q) (hn : 4 ≤ n) (hg : 0 < allGap q n)
    (hT : 0 < T) (he : Data.cost (allGap q n) ‖speed q n‖ ≤ ε*T) :
    Tracks q n T ε ∧ success q n T ∈ Set.Icc (1-ε^2) 1 := by
  have ht : Tracks q n T ε := fun _ h => leakage hn hg hT he h
  exact ⟨ht,ht.reads hq hn hT⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Runtime
