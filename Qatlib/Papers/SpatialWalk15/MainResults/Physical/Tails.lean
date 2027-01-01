/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.TraceAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common failure bound for spectral and coordinate tests

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- Event that the even trace exceeds the chosen threshold. -/
def traceTail (V : Type) [Fintype V] [DecidableEq V] (p : unitInterval) (k : ℕ) :=
  {G : SimpleGraph V | width k (scale (Fintype.card V) p)^(2*k) <
    Matrix.trace (centered p G ^ (2*k))}

/-- Event that a rooted power is too large. -/
def entryTail (p : unitInterval) (v : V) (k m : ℕ) :=
  {G : SimpleGraph V | width k (scale (Fintype.card V) p)^m < |rowSum p G v m|}

/-- Spectral failure probability with no assumptions on the random
eigenvectors. -/
theorem trace_tail (V : Type) [Fintype V] [DecidableEq V] (p : unitInterval)
    (hk : 0 < k) (hd : 2*(k:ℝ) ≤ scale (Fintype.card V) p) :
    chance p (traceTail V p k) ≤ (Fintype.card V:ℝ) * (1/4:ℝ)^k := by
  have h₀ : 0 < scale (Fintype.card V) p := lt_of_lt_of_le (by positivity) hd
  have ha := width_pos hk h₀
  apply le_of_mul_le_mul_left _ (pow_pos ha (2*k))
  refine (markov p (traceTail V p k) (fun G => Matrix.trace (centered p G ^ (2*k)))
    (fun G => even_trace_nonneg (centered_symm p G) k) (fun _ h => le_of_lt h)).trans ?_
  rw [mul_left_comm]
  exact (trace_moment V p hk hd).trans (mul_le_mul_of_nonneg_left
    (width_budget le_rfl (by omega) h₀.le) (Nat.cast_nonneg _))

/-- Repeating length m sufficiently often places the total half-length
between k and 2k. -/
theorem repeat_length (hm : 0 < m) (hu : m ≤ k) :
    ∃ r, k ≤ r*m ∧ r*m ≤ 2*k := by
  refine ⟨k/m+1,?_,?_⟩
  · rw [Nat.mul_comm]
    exact (Nat.lt_mul_div_succ k hm).le
  rw [Nat.add_mul,one_mul]
  have := Nat.div_mul_le_self k m
  omega

/-- Coordinate failure probability. Restarting the walk is essential
here since q powers of one row sum need not equal one longer row sum. -/
theorem entry_tail (p : unitInterval) (v : V) (hm : 0 < m) (hu : m ≤ k)
    (hd : 4*(k:ℝ) ≤ scale (Fintype.card V) p) :
    chance p (entryTail p v k m) ≤ (1/4:ℝ)^k := by
  obtain ⟨r,hk,hr⟩ := repeat_length hm hu
  have hk' : 0 < k := hm.trans_le hu
  have h₀ : 0 < scale (Fintype.card V) p := lt_of_lt_of_le (by positivity) hd
  have ha := width_pos hk' h₀
  have he : 2*(↑(r*m):ℝ) ≤ scale (Fintype.card V) p := by
    have : (↑(r*m):ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hr
    linarith
  apply le_of_mul_le_mul_left _ (pow_pos ha (2*(r*m)))
  refine (markov p (entryTail p v k m) (fun G => rowSum p G v m ^ (2*r))
    (fun G => by rw [pow_mul]; positivity) ?_).trans
    ((coordinate_moment p v m r (hk'.trans_le hk) he).trans (width_budget hk hr h₀.le))
  intro G h
  rw [show 2*(r*m) = m*(2*r) by ring,pow_mul,← pow_abs_two_mul (rowSum _ _ _ _)]
  exact pow_le_pow_left₀ (by positivity) (le_of_lt h) _

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
