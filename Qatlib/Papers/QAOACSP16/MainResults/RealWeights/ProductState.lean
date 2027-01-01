/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Hamiltonian
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A measured product state under arbitrary independent real laws

The true coefficients need only have a common upper magnitude
bound and a positive lower magnitude bound almost everywhere.
The description selected using the rounded circuit is assessed
on the original Hamiltonian.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Hamiltonian

open MeasureTheory Grid Pauli
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type} [Fintype V] {m k d : ℕ} {a B : ℝ} (H : Hamiltonian V m)
variable (M : Fin m → Measure (Input B)) [∀ i, IsProbabilityMeasure (M i)]

/-- Lower bound on the true second moment, derived from the
source's almost-sure bounds on the weight magnitudes. -/
theorem moment (ha : 0 < a) (ha' : ∀ i, ∀ᵐ w ∂M i, a ≤ |w.val|)
    (hw : ∀ i, (sites (H.symbol i)).card ≤ k) :
    Pauli.floor k a * m ≤ H.terms.mass M := by
  have he (i) : a^2 ≤ ∫ x, x.val ^ 2 ∂M i := by
    have h : (∫ _ : Input B, a^2 ∂M i) ≤ ∫ x, x.val ^ 2 ∂M i := by
      apply integral_mono_ae (integrable_const _) (integrable_square _)
      filter_upwards [ha' i] with w hw'
      rw [← sq_abs w.val]
      exact pow_le_pow_left₀ ha.le hw' _
    rwa [integral_const,probReal_univ,one_smul] at h
  have hi (i) : Pauli.floor k a ≤ H.terms.scale i ^ 2 * (∫ x, x.val ^ 2 ∂M i) := by
    simp only [terms,neg_sq,Pauli.floor,mul_pow]
    rw [mul_comm (a^2)]
    have hr := pow_le_pow_of_le_one radius_pos.1.le radius_pos.2.le (hw i)
    exact mul_le_mul (pow_le_pow_left₀ (pow_nonneg radius_pos.1.le _) hr 2) (he i)
      (sq_nonneg _) (sq_nonneg _)
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i))
  simp [mul_comm]

variable [DecidableEq V]

/-- Probability of obtaining a low-energy product state from
the supplied codes, including the finite auxiliary coins. -/
def success (k d : ℕ) (a B : ℝ) (w : Fin m → Input B)
    (q : Fin m → Code (Budget.cells (2*k) d B (Pauli.floor k a))
      (bits m (Budget.cells (2*k) d B (Pauli.floor k a)))) :=
  let v := Pauli.floor k a
  let N := Budget.cells (2*k) d B v
  (coins m (bits m N)).expect fun s =>
    let z := draw q s
    (H.terms.circuit (2*k) d B v z).probEvent fun y =>
      H.energy (fun i => (w i).val)
        (H.terms.result H.pattern k (Budget.shots_pos (2*k) d B v) z y) ≤
          -Budget.margin (2*k) d m B v

/-- A measurable set of actual inputs on which every sufficiently
precise input code yields conditional success at least 3/4. -/
theorem product_state (ha : 0 < a) (hB : 0 < B)
    (ha' : ∀ i, ∀ᵐ w ∂M i, a ≤ |w.val|) (hc : ∀ i, ∫ w, w.val ∂M i = 0)
    (hw : ∀ i, (sites (H.symbol i)).card ≤ k)
    (hd : ∀ j, (Finset.univ.filter fun i => j ∈ sites (H.symbol i)).card ≤ d)
    (hm : 0 < m) (hk : 0 < k) (hd' : 0 < d) :
    let v := Pauli.floor k a
    let N := Budget.cells (2*k) d B v
    let b := bits m N
    ∃ G : Set (Fin m → Input B), MeasurableSet G ∧
      1 - Budget.loss (2*k) d m B v ≤ (Measure.pi M).real G ∧
      ∀ w ∈ G, ∀ q : Fin m → Code N b, (∀ i, accurate (q i) (w i)) →
        3/4 ≤ H.success k d a B w q := by
  intro v N b
  obtain ⟨G,hG,hμ,hq⟩ := H.terms.guaranteed H.pattern (H.encodes hw) hB M hc (H.arity hw)
    (H.degree hd) hm (by positivity) hd' (floor_pos k ha) (H.moment M ha ha' hw)
  refine ⟨G,hG,hμ,fun w hw q he => (hq w hw q he).trans ?_⟩
  refine Greedy.Avg.mono _ fun s => Generalized.record_mono _ _ _ ?_
  intro y hy
  rw [H.energy_eq]
  exact neg_le_neg hy

end Qatlib.Papers.QAOACSP16.MainResults.RealWeights.Hamiltonian
