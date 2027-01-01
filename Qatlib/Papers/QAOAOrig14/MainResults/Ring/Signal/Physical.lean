/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Evaluation
public import Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal.Support

@[expose] public section

/-!
# Saturation of the marked-ring optimum

The two unit phases at the ends preserve zeros. At the
2p+2-site Fourier grid only the constant coefficient of the
alternating loss data can remain. Every supported measurement
then misses exactly one edge, giving the optimum with certainty.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal

open Matrix Optimization
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit
open Qatlib.Concepts.PhaseGeometry.Phase (IsPhase)
open Qatlib.Concepts.TrotterFormula.SuzukiFourth (responseP)

variable {n p : ℕ} (hn : n+3 = 2*p+2)
include hn

/-- The actual measurement amplitudes obey all nonzero frequency
constraints at the chosen ring size. -/
theorem filtered_state (β γ : Fin p → ℝ)
    {b u : ℂ} (hb : IsPhase b) (hu : IsPhase u)
    (he : responseP b (u :: gates p β γ) = target p) :
    filtered (state β γ (marked n)) := by
  intro x k hk
  have hN : Even (n+3) := ⟨p+1,by omega⟩
  obtain ⟨hs,hr⟩ := evaluation hN k hb β γ
  have h := advance k b _ hr u 1
  rw [← forwardP hN k _ hs,← forwardQ hN k _ hs,Matrix.one_mulVec,Matrix.one_mulVec] at h
  have hz := first_zero k b _ h (by rw [he]; exact vanishes hn hk)
  have hx := congrFun hz x
  rw [Pi.smul_apply,smul_eq_mul,bondP,Pi.smul_apply,smul_eq_mul,mode_apply,Pi.zero_apply] at hx
  have hu' : u ≠ 0 := by
    intro heq
    simp [IsPhase,heq] at hu
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hu')).resolve_left (wave_ne _)

/-- There is one physically feasible angle pair for which every
nonzero measured amplitude has the optimal modified cut value. -/
theorem marked_support :
    ∃ a ∈ box p, ∀ x, state a.1 a.2 (marked n) x ≠ 0 →
      marked n x = ((n+2:ℕ):ℝ) := by
  obtain ⟨a,ha,b,u,hb,hu,he⟩ := angles p
  exact ⟨a,ha,fun _ hx =>
    supported ⟨p+1,by omega⟩ (filtered_state hn _ _ hb hu he) hx⟩

/-- The marked-ring expectation attains its deterministic ceiling. -/
theorem marked_mean :
    ∃ a ∈ box p, observe (marked n) a.1 a.2 (marked n) = ((n+2:ℕ):ℝ) := by
  obtain ⟨a,ha,hs⟩ := marked_support hn
  refine ⟨a,ha,?_⟩
  calc
    _ = ∑ x, probability a.1 a.2 (marked n) x * ((n+2:ℕ):ℝ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : state a.1 a.2 (marked n) x = 0
      · simp [probability,h]
      · rw [hs x h]
    _ = _ := by rw [← Finset.sum_mul,probability_total,one_mul]

end Qatlib.Papers.QAOAOrig14.MainResults.Ring.Signal
