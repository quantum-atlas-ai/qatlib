/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Pauli.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A finite form of Corollary 7

Each Hamiltonian instance is sampled once. Conditional on that
instance, a fixed one-layer circuit is run repeatedly. The returned
description fixes a normalized product state of the original qubits.
The instance error tends to zero when the cube of the occurrence
bound divided by the number of terms tends to zero.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Pauli.Model

open Matrix Estimate Trial Generalized
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

variable {V P : Type} [Fintype V] [Fintype P] {m k d r : ℕ} {a B s : ℝ} (H : Model V P m)

/-- Real energy of the normalized product state described by the bits. -/
def productEnergy [DecidableEq V] (ω : Fin m → P) (x : V × Bool → Bool) :=
  (star (state x) ⬝ᵥ H.operator ω *ᵥ state x).re

/-- Description of the product state returned from the circuit outputs. -/
def result (ω : Fin m → P) (hr : 0 < r) (y : Fin r → V × Bool → Bool) :=
  best (H.drive.cost ω) hr y

variable [DecidableEq V] [DecidableEq P]
variable (ha : 0 < a) (hB : 0 < B)
variable (ha' : ∀ i p, a ≤ |H.weight i p|) (hb : ∀ i p, |H.weight i p| ≤ B)
variable (hc : ∀ i, (H.law i).expect (H.weight i) = 0)
variable (hw : ∀ i, (sites (H.symbol i)).card ≤ k)
variable (hd : ∀ v, (Finset.univ.filter fun i => v ∈ sites (H.symbol i)).card ≤ d)
variable (hm : 0 < m) (hk : 0 < k) (hd' : 0 < d)
include ha hB ha' hb hc hw hd hm hk hd'

/-- A large set of inputs admits conditional success probability
at least 1−1/s for the specified low product state energy. -/
theorem product_bound (hs : 0 < s) :
    let u := level k a B
    let D := Uniform.padded (2*k) d u
    1 - Uniform.loss (2*k) u * ((d:ℝ)^3/m) ≤
      eventMass (independentSampleLaw H.law) (fun ω =>
        1 - 1/s ≤ (shots (H.drive.cost ω) (angle (2*k)) (phaseAngle D / (2*B))).probEvent
          (fun y => H.productEnergy ω (H.result ω (rounds_pos (2*k) D u s) y) ≤
            -(factor k a B * m / Real.sqrt d))) := by
  intro u D
  have h := Uniform.real hB (H.bounded hb) (H.centered hc) (H.arity hw) (H.degree hd)
    hm (by positivity) hd' (floor_pos k ha) (H.mass_lower ha ha' hw) hs
  refine h.trans (eventMass_mono _ _ _ ?_)
  intro ω hω
  refine hω.trans (record_mono _ _ _ ?_)
  intro y hy
  rw [productEnergy,H.energy,Complex.ofReal_re]
  apply neg_le_neg
  refine le_trans (le_of_eq ?_) hy
  rw [factor,level]
  ring

/-- Corollary 7 for the true smallest eigenvalue of the full
noncommuting operator, with an explicit estimate on the probability
over the independent coefficients. -/
theorem ground_bound :
    1 - Uniform.loss (2*k) (level k a B) * ((d:ℝ)^3/m) ≤
      eventMass (independentSampleLaw H.law) (fun ω =>
        ground (H.operator ω) ≤ -(factor k a B * m / Real.sqrt d)) := by
  have h := H.product_bound ha hB ha' hb hc hw hd hm hk hd' (by norm_num : (0:ℝ) < 2)
  refine h.trans (eventMass_mono _ _ _ ?_)
  intro ω hω
  by_contra! he
  rw [FinDist.probEvent] at hω
  have hz : ∀ x, ¬H.productEnergy ω x ≤ -(factor k a B * m / Real.sqrt d) := by
    intro x hx
    exact he.not_ge ((ground_le (H.operator ω) (state_unit x)).trans hx)
  simp only [hz,Finset.filter_false,Finset.sum_empty] at hω
  norm_num at hω

end Qatlib.Papers.QAOACSP16.MainResults.Pauli.Model
