/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapWindowMotion
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapObserved
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Low-energy norm at the actual final time
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent LinearEvolution Tunneling
open Qatlib.Papers.SwitchAdiab12.MainResults Spectral
open Finset Real Set Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ} {s δ : ℝ}


variable {T : ℝ}

/-- Limiting value of the scalar filter at the right endpoint. -/
def peak : ℝ := (1/240:ℝ)^2

/-- Actual filtered norm on the right side of the physical cut. -/
def signal (n : ℕ) (T s : ℝ) :=
  ‖window n s (side n (evolved n T s))‖

/-- Normalization gives signal at most one at every physical time. -/
theorem signal_bound (hn : 4 ≤ n) (hs : s ∈ Icc (0:ℝ) 1) (T : ℝ) :
    signal n T s ∈ Icc (0:ℝ) 1 := by
  refine ⟨norm_nonneg _,?_⟩
  have hu := (side n).le_opNorm (evolved n T s)
  rw [evolved_norm,mul_one] at hu
  exact ((window n s).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (window_bound hn hs)).trans
      (hu.trans (side_bound n)))

private theorem eigenvalue_window (hn : 4 ≤ n) (hδ : δ ∈ Ioc (0:ℝ) (1/10)) :
    let e := groundEnergy (aux n (1-δ))
    scalarWindow n e ∈ Icc (0:ℝ) 1 ∧ peak-δ ≤ scalarWindow n e := by
  have hs : 1-δ ∈ Icc (0:ℝ) 1 := ⟨by linarith [hδ.2],by linarith [hδ.1]⟩
  let e := groundEnergy (aux n (1-δ))
  have ha : IsSelfAdjoint (aux n (1-δ)) := lift_self (well_self _ _)
  have hl : 0 ≤ stretch n*e :=
    mul_nonneg (by unfold stretch;positivity) (aux_range hn hs (ground_isLeast ha).1).1
  have hx : stretch n*e ≤ (δ+1/6)/8 := by
    have hp : 0 < n := by omega
    rw [stretch,← div_eq_inv_mul,div_le_iff₀ (by positivity)]
    unfold e
    linarith only [near_terminal hn hs]
  let z := max (1/40-stretch n*e) 0
  have hz : 0 ≤ z := le_max_right _ _
  have ht : z ≤ 1 := max_le (by linarith) zero_le_one
  have he : 1/240-δ/8 ≤ z := le_trans (by linarith only [hx]) (le_max_left _ _)
  have hp : peak-δ ≤ z^2 := by
    unfold peak
    linarith only [sq_nonneg (z-1/240),he,hδ.1]
  exact ⟨⟨sq_nonneg z,(pow_le_pow_left₀ hz ht 2).trans_eq (one_pow _)⟩,hp⟩

/-- The physical state enters the last segment with nearly maximal
low-energy signal on the right. -/
theorem prefix_signal (hr : Ready n δ) (hδ : δ ∈ Ioc (0:ℝ) (1/10)) (ht : 0 < T) :
    peak-δ-prefixError n δ T ≤ signal n T (1-δ) := by
  have hn := hr.1
  have hd : δ ∈ Ioo (0:ℝ) 1 := ⟨hδ.1,by linarith [hδ.2]⟩
  obtain ⟨z,hz,he,hp⟩ := prefix_estimate hr hd ht
  obtain ⟨hc,hl⟩ := eigenvalue_window (by omega : 4 ≤ n) hδ
  have hm := functional_apply n (1-δ) (scalarWindow n) z he
  exact (sub_le_sub hl hp).trans
    (observed (window_self _ _) (side_self n) (evolved_norm n T _) hz hc.1 hc.2 hm)

/-- End-to-end finite estimate for the actual trajectory. The endpoint
can be degenerate. The only multiplier of the run duration is exponentially
small in the size, with an explicit prefactor. -/
theorem terminal_signal (hr : Ready n δ) (hδ : δ ∈ Ioc (0:ℝ) (1/10)) (ht : 0 < T) :
    peak-4*δ-(prefixError n δ T+δ*(T*leak n)) ≤ signal n T 1 := by
  have hi := prefix_signal hr hδ ht
  have hf := filter_motion hr.1 hδ ht
  unfold signal at *
  linarith only [hi,hf]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
