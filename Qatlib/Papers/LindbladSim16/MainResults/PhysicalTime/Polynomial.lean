/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime.Scale

@[expose] public section

/-!
# An explicit polynomial for the physical-time reading of the abstract
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Ordinary
open Qatlib.Papers.LindbladSim16.MainResults.Native (factor)

variable {D n m q : ℕ} {s t ε c : ℝ}

open Polynomial

/-- Induced size polynomial after converting the scale of Eq. (7)
into a multiplier. The input-length polynomials are independent of
time, accuracy and the particular Pauli coefficients. -/
def price (M Q S : Polynomial ℕ) : Polynomial ℕ :=
  (S+1)^3 * Ordinary.family M Q

theorem price_eval (M Q S : Polynomial ℕ) (n : ℕ) :
    (((price M Q S).eval n : ℕ):ℝ) =
      16*(Ordinary.price n (M.eval n) (Q.eval n):ℝ)*(((S.eval n:ℕ):ℝ)+1)^3 := by
  simp only [price,eval_mul,eval_pow,eval_add,eval_one,Ordinary.family_eval]
  push_cast
  ring

private theorem account (p r : ℝ) (hp : 0 ≤ p) (hr : p ≤ r) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (he : 0 < ε) (hs : s ≤ c) :
    p*factor (scale (t*s)) (accuracy ε) ≤
      16*r*(c+1)^3*(scale t*length t ε^2) := by
  refine (mul_le_mul_of_nonneg_left (estimate ht he hc hs) hp).trans ?_
  have ha : 4*p ≤ 16*r := by linarith only [hp,hr]
  have hb : 0 ≤ (c+1)^3*(scale t*length t ε^2) := by have := time_pos t; positivity
  exact (show p*(4*(c+1)^3*(scale t*length t ε^2)) =
      4*p*((c+1)^3*(scale t*length t ε^2)) by ring).le.trans
    ((mul_le_mul_of_nonneg_right ha hb).trans_eq (by ring))

variable (L : Lists D m q) (d : Fin D ≃ Reg n) (M Q S : Polynomial ℕ)
    (hm : m ≤ M.eval n) (hq : q ≤ Q.eval n) (hs : L.scale ≤ S.eval n)
    (hp : Native.ProductLists d L)

include hm hq hs hp

/-- All physical times and positive tolerances, with the time
overhead floored at one and the logarithm kept positive. -/
theorem all_times (ht : 0 ≤ t) (he : 0 < ε) :
    Achieves L d t ht ε ((((price M Q S).eval n:ℕ):ℝ)*(scale t*length t ε^2)) := by
  apply (Ordinary.universal L d hp ht he).mono
  rw [price_eval]
  exact account _ _ (Nat.cast_nonneg _) (Nat.cast_le.mpr (price_mono hm hq n))
    (Nat.cast_nonneg _) ht he hs

/-- At physical time at least one, the explicit cost is quadratic in
the logarithm of t/ε with no upper bound on this ratio. -/
theorem physical (ht : 1 ≤ t) (he : 0 < ε) (hx : 1 < Real.log (t/ε)) :
    Achieves L d t (zero_le_one.trans ht) ε
      (16*(((price M Q S).eval n:ℕ):ℝ)*t*Real.log (t/ε)^2) := by
  have ht' := zero_le_one.trans ht
  rcases le_total ε 2 with hu|hu
  · apply (all_times L d M Q S hm hq hs hp ht' he).mono
    rw [show scale t = t from max_eq_right ht]
    have h := pow_le_pow_left₀ (zero_lt_one.trans (length_gt t he)).le
      (regular_length ht he hu hx) 2
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h ht')
      (Nat.cast_nonneg ((price M Q S).eval n))).trans_eq (by ring)
  · exact achieves (identity d) (by rw [Nat.cast_zero]; positivity) (vacuous L ht' hu)

end Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime
