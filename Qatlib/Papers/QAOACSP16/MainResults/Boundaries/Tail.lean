/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Deviation
public import Qatlib.Papers.QAOACSP16.MainResults.Generalized.Return
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A high probability guarantee independent of the maximum degree

The numerator and squared threshold each contain the same γ² factor.
Cancellation leaves the reciprocal of the number of terms.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Readout Estimate Selection Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

/-- An elementary second-moment tail inequality for a random lower
bound on the observed score. -/
theorem lower_tail {X : Type} [Fintype X] (L : FinDist X) (f g : X → ℝ)
    {T B : ℝ} (ht : 0 < T) (h : ∀ x, 2*T + g x ≤ f x)
    (he : L.expect (fun x => g x ^ 2) ≤ B) :
    1-B/T^2 ≤ eventMass L (fun x => T ≤ f x) := by
  let E x := if T ≤ f x then (1 : ℝ) else 0
  have eq : L.expect E = eventMass L (fun x => T ≤ f x) := by
    simp [E,FinDist.expect,eventMass,Finset.sum_filter,mul_ite]
  have b (x : X) : T^2 ≤ g x^2 + T^2 * E x := by
    unfold E
    split
    · linarith [sq_nonneg (g x)]
    next hl =>
      have hx : T ≤ -g x := by linarith [h x]
      simpa using pow_le_pow_left₀ ht.le hx 2
  have k := Avg.mono L b
  rw [Avg.constant, Avg.add, Avg.mul, eq] at k
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  linarith only [k,he]

/-- Constant in the input failure rate. -/
def loss (k : ℕ) (v : ℝ) := 4*fluctuation k / (rate k v)^2

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
  {m k D : ℕ} {v γ : ℝ} (A : Drive V P m)

omit [DecidableEq P] in
/-- The deterministic part of the lower bound is at least twice the
required instance threshold. -/
theorem signal (ha : A.bounded) (hi : Function.Injective A.support)
    (hd : A.degree D) (hs : D*γ^2 ≤ 1) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (hw : ∀ i, (A.support i).card ≤ k) (hmass : v*m ≤ Generalized.mass A)
    (hl : (2:ℝ)^k * γ ≤ rate k v) (x : Fin m → P) :
    2 * (rate k v * m * γ / 2) + deviation A k γ x ≤
      Generalized.value A (angle k) γ x := by
  apply le_trans _ (realized A γ x ha hi hd hs hγ hg hw)
  have e := mul_le_mul_of_nonneg_left hmass (mul_nonneg (gain_pos k).le hγ)
  have r := mul_le_mul_of_nonneg_right hl (mul_nonneg (Nat.cast_nonneg m) hγ)
  unfold Selection.rate at r ⊢
  unfold deviation
  linarith only [e,r]

/-- The same phase and mixer as in the original implementation give
an instance tail of order 1/m for distinct nonempty characters. -/
theorem instances (ha : A.bounded) (hc : A.centered) (hi : Function.Injective A.support)
    (hd : A.degree D) (hw : ∀ i, (A.support i).card ≤ k)
    (hm : 0 < m) (hD : 0 < D) (hv : 0 < v) (hmass : v*m ≤ Generalized.mass A)
    (hl : slack k ≤ rate k v * Real.sqrt D) :
    1 - loss k v / m ≤ eventMass A.samples (fun x =>
      rate k v * m / (2 * Real.sqrt D) ≤ Generalized.value A (angle k) (phaseAngle D) x) := by
  obtain ⟨hp,hu,hs,_⟩ := phase_scale hD
  have hq : (2:ℝ)^k * phaseAngle D ≤ rate k v := by
    rw [phaseAngle, mul_one_div, div_le_iff₀ (by positivity)]
    refine le_trans ?_ hl
    unfold slack error
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hr := rate_pos k hv
  have h := lower_tail A.samples _ _ (by positivity : 0 < rate k v * m * phaseAngle D / 2)
    (signal A ha hi hd hs.le hp.le hu hw hmass hq)
    (deviation_second A ha hc hi hd hs.le hp.le hu hw)
  have e : fluctuation k * m * phaseAngle D ^ 2 / (rate k v * m * phaseAngle D / 2)^2 =
      loss k v / m := by
    unfold loss
    field_simp
    ring
  rw [e, show rate k v * m * phaseAngle D / 2 = rate k v * m / (2 * Real.sqrt D) by
    rw [phaseAngle]; ring] at h
  exact h

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
