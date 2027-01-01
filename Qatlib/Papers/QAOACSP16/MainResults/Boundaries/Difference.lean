/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Phase
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# First-order change on deleting one phase

The derivative is taken at the unchanged full product. Consequently all
deleted coordinates can be estimated with the same real response on the
Boolean cube, even if those coordinates have dependent neighborhoods.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Readout PredicateFour.Typicality PredicateFour.CSPModel Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype P] {m k D : ℕ}
variable (A : Drive V P m) (γ : ℝ) (I : Finset (Fin m)) (ω : Fin m → P)

/-- A two-sided deterministic bound survives arbitrary finite averaging. -/
theorem abs_average {X : Type} [Fintype X] (L : FinDist X) {f : X → ℝ} {C : ℝ}
    (h : ∀ x, |f x| ≤ C) : |L.expect f| ≤ C := by
  have hl := Avg.mono L fun x => (abs_le.mp (h x)).1
  have hu := Avg.mono L fun x => (abs_le.mp (h x)).2
  rw [Avg.constant] at hl hu
  exact abs_le.mpr ⟨hl,hu⟩

/-- A backward rotation changes a real component by its signed tangent
up to a quadratic error. -/
theorem rotate {z : ℂ} (hz : ‖z‖ ≤ 1) {u γ : ℝ} (hu : |u| ≤ γ) (hg : γ ≤ 1) :
    |z.re - (z * Complex.exp (Complex.I * (↑(-u) : ℂ))).re -
      u * (z * Complex.I).re| ≤ γ ^ 2 := by
  let t := Complex.exp (Complex.I * (↑(-u) : ℂ))
  have e : z - z*t - (u : ℂ) * (z*Complex.I) = z * ((1+Complex.I * ↑(-u)) - t) := by
    push_cast
    ring
  have h : ‖z - z*t - (u : ℂ) * (z*Complex.I)‖ ≤ γ ^ 2 := by
    rw [e,norm_mul,norm_sub_rev]
    apply (mul_le_of_le_one_left (norm_nonneg _) hz).trans
    apply (Estimate.exp_linear (x := -u) (by rw [abs_neg]; exact hu.trans hg)).trans
    rw [abs_neg]
    exact pow_le_pow_left₀ (abs_nonneg _) hu _
  have h' := (Complex.abs_re_le_norm _).trans h
  simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h'

variable [Fintype V] [DecidableEq V]

/-- The linear change is exactly one Walsh coefficient of the tangent. -/
theorem change_one (ha : A.bounded) (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (S : Finset V) {z : ℂ} (hz : ‖z‖ ≤ 1) {j : Fin m} (hj : j ∈ I) :
    |response A γ I ω S z - response A γ (I.erase j) ω S z -
      (2*γ*A.amplitude j (ω j)) * Walsh.coeff (tangent A γ I ω S z) (A.support j)| ≤ γ^2 := by
  rw [response,response,Walsh.coeff,← Partition.normalized,← Avg.mul,
    ← Avg.sub,← Avg.sub]
  apply abs_average
  intro x
  let u := 2*γ*A.amplitude j (ω j) * charFun (A.support j) x
  let b := z * plane A γ I ω x
  have he : A.turn j (-γ) x (ω j) = Complex.exp (Complex.I * (↑(-u) : ℂ)) := by
    unfold Drive.turn u
    push_cast
    ring_nf
  have hb : ‖b‖ ≤ 1 := by rwa [show b = z * plane A γ I ω x by rfl,norm_mul,plane_norm,mul_one]
  have h := rotate hb (Estimate.argument ha hγ j x (ω j)) hg
  rw [plane_delete _ _ _ _ hj,he,← mul_assoc]
  rw [show
      charFun S x * (z * plane A γ I ω x).re -
        charFun S x * (z * plane A γ I ω x * Complex.exp (Complex.I * (↑(-u) : ℂ))).re -
        (2 * γ * A.amplitude j (ω j)) *
          (tangent A γ I ω S z x * charFun (A.support j) x) =
      charFun S x * (b.re - (b * Complex.exp (Complex.I * (↑(-u) : ℂ))).re -
        u * (b * Complex.I).re) by unfold tangent b u; ring,
    abs_mul, Walsh.abs_char, one_mul]
  exact h

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
