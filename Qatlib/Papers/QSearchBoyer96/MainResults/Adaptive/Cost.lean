/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Simultaneous query and gate counts on successful precision choices
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend

/-- The exact sum of the two Grover-query charges. -/
def queries (N : ℕ) (c : ℝ) (z : Fin (first N c)) :=
  (first N c - 1) + (nextSize N c z - 1)

/-- The initial and conditional circuits are both counted, including their
Fourier gates in the same macro-gate convention as the one-stage theorem. -/
theorem charges (hN : 0 < N) (S : Finset (Fin N)) (c : ℝ) (z : Fin (first N c)) :
    let A := countedAECircuit (first N c) (QFTMatrix N) (⟨0,hN⟩ : Fin N)
    let B := countedAECircuit (nextSize N c z) (QFTMatrix N) (⟨0,hN⟩ : Fin N)
    IsUnitaryCircuit A ∧ IsUnitaryCircuit B ∧
    QueryCount A + QueryCount B = queries N c z ∧
    GateCount A + GateCount B = 5 * queries N c z + 6 := by
  obtain ⟨ha,hb,hu⟩ := counted hN S (start N c)
  obtain ⟨ha',hb',hu'⟩ := counted hN S (sizes N c z).2
  dsimp only
  refine ⟨hu,hu',by rw [ha,ha'];rfl,?_⟩
  rw [hb,hb',queries]
  omega

/-- Uniform upper bound, including requests below the minimum precision. -/
theorem round_up {x y : ℝ} (hy : 2 ≤ y) (hx : x ≤ y) : (dyadic x : ℝ) < 2*y := by
  obtain ⟨j,h⟩ := shape y
  have hl : dyadic x ≤ dyadic y := by
    rw [h]
    exact least (h ▸ two_le y) (hx.trans (by rw [← h];exact covers y))
  exact lt_of_le_of_lt (by exact_mod_cast hl) (dyadic_lt hy)

/-- The cost is controlled by the observed count amplitude. -/
theorem budget {c b : ℝ} (hN : 0 < N) (hc : 14 ≤ c)
    (z : Fin (first N c)) (hb : 1 ≤ b) (hu : sqrt (estimate N z) ≤ b) :
    (queries N c z : ℝ) < 2*c*sqrt N*(1+b) := by
  have hp : 0 < c := by linarith
  have hs : 1 ≤ sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
  have he : 2 ≤ c*sqrt N := by nlinarith only [hc,hs]
  have hd : 2 ≤ c*sqrt N*b := by nlinarith only [he,hb]
  have hv : c * sqrt (estimate N z * N) ≤ c*sqrt N*b := by
    rw [Real.sqrt_mul (nonnegative _ _),mul_comm _ (sqrt N),← mul_assoc]
    gcongr
  have hi : (queries N c z : ℝ) ≤ (first N c:ℝ) + nextSize N c z := by
    exact_mod_cast Nat.add_le_add (Nat.sub_le _ 1) (Nat.sub_le _ 1)
  refine hi.trans_lt ?_
  rw [show 2*c*sqrt N*(1+b) = 2*(c*sqrt N)+2*(c*sqrt N*b) by ring]
  exact add_lt_add (dyadic_lt he) (round_up hd hv)

/-- Even a first label at the other peak gives the stated order of
growth. The maximum covers zero solutions with the initial √N charge. -/
theorem good_cost {c : ℝ} (hN : 0 < N) (ht : t ≤ N) (hc : 14 ≤ c)
    {z : Fin (first N c)} (hz : z ∈ close (first N c) (phase N t)) :
    (queries N c z : ℝ) < 5*c*sqrt N*max 1 (sqrt t) := by
  have hu := (abs_le.mp ((accuracy hN ht hz).trans (first_bound N c hc))).2
  have hm : 1 ≤ max 1 (sqrt t) := le_max_left _ _
  have ht' : sqrt t ≤ max 1 (sqrt t) := le_max_right _ _
  have hb : sqrt (estimate N z) ≤ 5/4 * max 1 (sqrt t) := by
    linarith only [hu,hm,ht',small.2.1]
  refine (budget hN hc z (by linarith) hb).trans_le ?_
  have hp : 0 < c := by linarith
  nlinarith only [mul_nonneg (by positivity : 0 ≤ c * sqrt N) (sub_nonneg.mpr hm),
    (by positivity : 0 ≤ c * sqrt N)]

end Qatlib.Papers.QSearchBoyer96.MainResults.Adaptive
