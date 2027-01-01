/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Routine
public import Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A short-circuiting dyadic counter and its exact expected charge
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


/-- Start at grid 2·2ⁱ. A nonzero readout exits the loop immediately.
The continuation needs only the stopping index. -/
def loop (N : ℕ) (next : ℕ → Routine) (i : ℕ) : ℕ → Routine
  | 0 => next i
  | n+1 => .measure false (grid i) (valid_grid i) (fun z =>
      if estimate N z = 0 then loop N next (i+1) n else next (i+1))

theorem choose {X : Type} [Fintype X] (q : FinDist X) (E : X → Prop) (a b : ℝ) :
    q.expect (fun x => if E x then a else b) = b + chance q E * (a-b) := by
  have he : ∀ x, (if E x then a else b) = b + (a-b) * (if E x then 1 else 0) := by
    intro x
    split <;> ring
  simp_rw [he]
  rw [combine,fixed_average,scale_average,of_indicator,mul_comm]

theorem unfold_loop (hN : 0 < N) (S : Finset (Fin N)) (p : ℝ) (f : ℤ → ℝ)
    (next : ℕ → Routine) (i n : ℕ) :
    let E := eval hN S p f
    E (loop N next i (n+1)) = p * grid i + (E (next (i+1)) +
      chance (counting hN S (valid_grid i)) (fun z => estimate N z = 0) *
        (E (loop N next (i+1) n) - E (next (i+1)))) := by
  dsimp only
  rw [loop,observe]
  simp only [Access.select,Bool.false_eq_true,ite_false,apply_ite (eval hN S p f)]
  rw [choose]

theorem partial_loop (hN : 0 < N) (S : Finset (Fin N)) (p : ℝ) (f : ℤ → ℝ)
    (next : ℕ → Routine) (i n : ℕ) (h : i+n ≤ basicApproxCountLoopCap N) :
    let E := eval hN S p f
    survival hN S i * (E (loop N next i n) - E (next i)) =
      ∑ j ∈ Ico i (i+n), survival hN S j * stepChange p (fun k => E (next k)) j := by
  dsimp only
  induction n generalizing i with
  | zero => simp [loop]
  | succ n ih =>
    have hi := ih (i+1) (by omega)
    rw [unfold_loop,sum_eq_sum_Ico_succ_bot (by omega : i < i + n.succ)]
    rw [show i+n.succ = i+1+n by omega,← hi,
      survival_succ hN S (by omega : i < basicApproxCountLoopCap N),stepChange]
    ring

theorem loop_average (hN : 0 < N) (S : Finset (Fin N)) (p : ℝ) (f : ℤ → ℝ)
    (next : ℕ → Routine) :
    eval hN S p f (loop N next 0 (basicApproxCountLoopCap N)) =
      (doubling hN S).expect (fun ω =>
        p * spent N ω + eval hN S p f (next (basicApproxCountStop N ω))) := by
  have he := partial_loop hN S p f next 0 (basicApproxCountLoopCap N) (by omega)
  dsimp only at he
  rw [survival_zero,one_mul,zero_add,← range_eq_Ico] at he
  rw [record_sum _ _ _ (fun k => eval hN S p f (next k)),← he]
  ring

end Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
