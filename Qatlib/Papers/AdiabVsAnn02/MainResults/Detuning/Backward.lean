/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.RightBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Propagating a positive excess from a trailing site to a cut
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

/-- One nonnegative contribution carried from site j to each preceding edge. -/
def carry (r : ℝ) (x : ℕ → ℝ) (j i : ℕ) := if i ≤ j then r*(x j)^2 else 0

private theorem carry_step (hr : 0 ≤ r) (x : ℕ → ℝ) (j i : ℕ) :
    carry r x j i ≤ r*(x i)^2+carry r x j (i+1) := by
  rcases lt_trichotomy i j with h|h|h
  · rw [carry,carry,ite_eq_left h.le,ite_eq_left (show i+1 ≤ j from h)]
    exact le_add_of_nonneg_left (by positivity)
  · subst i
    simp [carry]
  simp only [carry,ite_eq_right h.not_ge,ite_eq_right (show ¬i+1 ≤ j by omega),add_zero]
  positivity

private theorem row_step (hm : Mode 3 n s x) (hr : 0 ≤ r) (hi : i ≤ n)
    (hd : outgoing n i s p δ+incoming n i s p δ+r ≤ excess 3 n i s x)
    (he : nextBond n i s*x i*x (i+1)+carry r x j (i+1) ≤ outgoing n i s p δ*(x i)^2) :
    incoming n i s p δ*(x i)^2+carry r x j i ≤ prevBond n i s*x (i-1)*x i := by
  linarith only [he,carry_step hr x j i,mul_le_mul_of_nonneg_right hd (sq_nonneg (x i)),
    congrArg (fun y => y*x i) (hm.row hi)]

/-- On a trailing segment, the incoming ground-state flux covers the
incoming charge and at least one selected residual contribution. -/
theorem trailing (hn : 1000000 ≤ n) (hm : Mode 3 n s x)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (hr : 0 ≤ r) (hj : j ≤ n)
    (hd : ∀ m, k < m → m ≤ n →
      outgoing n m s p δ+incoming n m s p δ+r ≤ excess 3 n m s x)
    (hi : i ≤ n) (hk : k < i) :
    incoming n i s p δ*(x i)^2+carry r x j i ≤ prevBond n i s*x (i-1)*x i := by
  induction hi using Nat.decreasingInduction with
  | self =>
    apply row_step hm hr le_rfl (hd _ hk le_rfl)
    simp [next_last,outgoing_last (by omega : 0 < n),carry,show ¬n+1 ≤ j by omega]
  | of_succ i hi ih =>
    have he := ih (by omega)
    rw [prevBond,ite_eq_right (Nat.succ_ne_zero i),Nat.succ_sub_one] at he
    have hh := pair_inequality hp hn hi hm.time.2 δ (x i) (x (i+1))
    apply row_step hm hr (show i ≤ n by omega) (hd i hk (by omega))
    linarith only [he,hh]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
