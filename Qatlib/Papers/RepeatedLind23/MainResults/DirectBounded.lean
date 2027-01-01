/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.DirectTheorem

@[expose] public section

/-!
# Bounded normalized durations and the fixed-count regime

The logarithmic estimate is uniform on a bounded set of local durations.
The constant per location is explicit, so the number of baths remains
visible when it is not held fixed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Papers.RepeatedLind23.MainResults.Signal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability

variable {D m L : ℕ} {K : Fin m → ℕ}
open Qatlib.Papers.RepeatedLind23.MainResults.IterativeQubitization

variable {n : ℕ} {t ε : ℝ}

private theorem scale_log {x L : ℝ} (hx : 0 ≤ x) (hL : 1 < L) (hs : x^2 ≤ L) :
    x ≤ 2*(L / Real.log L) := by
  have hp := zero_lt_one.trans hL
  have hl : Real.log L ≤ 2*Real.sqrt L := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
    rw [Real.log_sqrt hp.le] at h
    linarith
  rw [← mul_div_assoc,le_div_iff₀ (Real.log_pos hL)]
  have h := mul_le_mul ((Real.le_sqrt hx hp.le).mpr hs) hl
    (Real.log_pos hL).le (Real.sqrt_nonneg _)
  linarith only [h,Real.sq_sqrt hp.le]

private theorem bounded_pulse (hm : 0 < m) (hn : 0 < n) (he : 0 < ε)
    (hL : 1 < Real.log (1/ε)) (hk : 13824000 * ((m : ℝ) * n)^2 * ε^3 ≤ 1)
    (α s : ℝ) (hs : (max (2*|s|) 1)^2 ≤ Real.log (1/ε)) :
    let d := cutoff m n ε s
    ((selects α d + fixed α d : ℕ) : ℝ) ≤ 4005 * qsvtLogFactor ε := by
  intro d
  have h := scaled_degree hm hn he hL hk hs
  have hh : 2*|s| ≤ 2*qsvtLogFactor ε :=
    scale_log (by positivity) hL
      ((pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2).trans hs)
  have hd : (d : ℝ) ≤ Signal.degree s (tolerance m n ε / 2) :=
    Nat.cast_le.mpr (min_le_right _ _)
  have hb : ((selects α d + fixed α d : ℕ) : ℝ) ≤ 28*(d : ℝ) + 1 := by
    unfold selects fixed
    split <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) d]
  linarith only [h,hh,hd,hb,log_factor_ge_one hL]

/-- Bound on every local scaled duration, with a floor of one for short pulses. -/
def Bounded (a : Terms D L) (v : ∀ i, Terms D (K i)) (ω : Fin m → ℝ) (n : ℕ) (t B : ℝ) :=
  ∀ i, max (2*|coefficientMass (weight m a (v i) (ω i) (t/n)) * (t/n)|) 1 ≤ B

/-- For bounded durations and the indicated precision, the logarithmic work
cost holds per collision, including the coherent workspace gates. -/
theorem bounded_work {G : GKSL D} {a : Terms D L} {v : ∀ i, Terms D (K i)} {p ω : Fin m → ℝ}
    {w : ∀ i, Word D L (K i)} {u : Fin m → List ℕ} {B : ℝ}
    (hm : 0 < m) (hn : 0 < n) (he : 0 < ε)
    (hL : 1 < Real.log (1/ε)) (hk : 13824000 * ((m : ℝ) * n)^2 * ε^3 ≤ 1)
    (hs : Bounded a v ω n t B) (hB : B^2 ≤ Real.log (1/ε))
    (h : Runs G a v p ω n t ε (degrees a v ω n t ε) w u) :
    (work n w : ℝ) ≤ 4005 * m * n * qsvtLogFactor ε := by
  obtain ⟨_,_,_,hq,hg,_⟩ := h
  rw [work,charge_eq,Nat.cast_mul,Nat.cast_sum]
  have hb (i : Fin m) : ((adjointQueryCount (w i) + adjointGateCount (w i) : ℕ) : ℝ) ≤
      4005 * qsvtLogFactor ε := by
    rw [hq,hg]
    exact bounded_pulse hm hn he hL hk _ _
      ((pow_le_pow_left₀ (by positivity) (hs i) 2).trans hB)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans (le_of_eq (by ring))

/-- For any common bound on the physical lists and step duration at most
one, the corresponding normalized pulses also satisfy the same bound. -/
theorem bounded_lists (hm : 0 < m) (a : Terms D L) (v : ∀ i, Terms D (K i)) (ω : Fin m → ℝ)
    (hn : 0 < n) (ht : 0 < t) (hτ : t/n ≤ 1) :
    Bounded a v ω n t (maximum hm a v ω) := by
  intro i
  exact (scaled_time hm a (v i) (ω i) (by positivity) hτ).trans
    (Thermal.le_peak hm (fun j => scale a (v j) (ω j)) i)

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
