/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Appendix.Charges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The probability of reaching a dyadic count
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


/-- The first stop index never exceeds the deterministic cap. -/
theorem stop_cap (ω : History N) :
    basicApproxCountStop N ω ≤ basicApproxCountLoopCap N := by
  unfold basicApproxCountStop
  split <;> omega

theorem reaches (ω : History N) (hl : k < basicApproxCountLoopCap N) :
    k < basicApproxCountStop N ω ↔ prefixZero N k ω := by
  refine ⟨?_,basicApproxCountStop_of_prefix hl ω⟩
  intro hs l h
  unfold basicApproxCountStop at hs
  split at hs
  · rename_i i hi
    have hl' : l < i := Fin.lt_def.mpr (by omega)
    simpa using! (Fin.mem_find?_iff.mp hi).2 l hl'
  · rename_i hi
    simpa using! (Fin.find?_eq_none_iff.mp hi) l

def grid (k : ℕ) : ℕ := 2 * 2^k

theorem valid_grid (k : ℕ) : 2 ≤ grid k :=
  Nat.le_mul_of_pos_right _ (by positivity)

def survival (hN : 0 < N) (S : Finset (Fin N)) (k : ℕ) :=
  chance (doubling hN S) (prefixZero N k)

theorem survival_zero (hN : 0 < N) (S : Finset (Fin N)) :
    survival hN S 0 = 1 := by
  have he : prefixZero N 0 = fun _ => True := by
    funext ω
    simp [prefixZero]
  simp [survival,he,chance,FinDist.sum_one]

theorem product (hN : 0 < N) (S : Finset (Fin N)) (k : ℕ) :
    survival hN S k =
      ∏ l : Fin (basicApproxCountLoopCap N), if l.val < k then loopZeroMass hN S l else 1 := by
  rw [survival,chance,sum_filter]
  exact basicApproxCount_prefix_zero_factor hN S k

theorem survival_succ (hN : 0 < N) (S : Finset (Fin N))
    (hk : k < basicApproxCountLoopCap N) :
    survival hN S (k+1) = survival hN S k *
      chance (counting hN S (valid_grid k)) (fun z => estimate N z = 0) := by
  let a : Fin (basicApproxCountLoopCap N) := ⟨k,hk⟩
  have hp : chance (counting hN S (valid_grid k)) (fun z => estimate N z = 0) =
      loopZeroMass hN S a := by
    rw [chance,sum_filter]
    rfl
  have he : ∀ l : Fin (basicApproxCountLoopCap N),
      (if l.val < k+1 then loopZeroMass hN S l else 1) =
      (if l.val < k then loopZeroMass hN S l else 1) *
        (if l = a then loopZeroMass hN S l else 1) := by
    intro l
    by_cases h : l = a
    · subst l
      simp [a]
    · have hv : l.val ≠ k := fun h' => h (Fin.ext h')
      simp only [ite_eq_right h,mul_one,show l.val < k+1 ↔ l.val < k by omega]
  rw [product,product,hp]
  simp_rw [he]
  rw [prod_mul_distrib,prod_ite_eq',ite_eq_left (mem_univ a)]

end Qatlib.Papers.AmpEstBrass00.MainResults.Adaptive
