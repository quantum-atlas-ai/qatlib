/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Cosine
public import Qatlib.Papers.QAOACSP16.MainResults.Boundaries.Deleted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pointwise contribution from restoring the marked weight

The derivative at the complete phase, including the restored term, is
used throughout. Its singleton contribution is positive at the original
mixer angle for each realization.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Boundary

open Readout Estimate PredicateFour.Typicality PredicateFour.CSPModel Greedy

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] {m k D : ℕ}
  (A : Drive V P m) (γ : ℝ) (ω : Fin m → P)

/-- At the marked support the two Walsh signs multiply to one. -/
theorem tangent_self (I : Finset (Fin m)) (S : Finset V) (z : ℂ) :
    Walsh.coeff (tangent A γ I ω S z) S =
      uniformCube.expect (fun x => (z * plane A γ I ω x * Complex.I).re) := by
  rw [Walsh.coeff, ← Partition.normalized]
  apply congrArg uniformCube.expect
  funext x
  rw [tangent, mul_comm (charFun S x),mul_assoc, Walsh.mul_self, mul_one]

/-- Linear contribution of one mixer branch after restoring its weight. -/
def principal (k : ℕ) (i : Fin m) (F : Finset V) :=
  if i ∈ A.crossed F then
    2 * γ * A.amplitude i (ω i)^2 *
      Walsh.coeff (tangent A γ (A.crossed F) ω (A.support i)
        (weight (angle k) (A.support i) F)) (A.support i)
  else 0

/-- A singleton has no remaining imaginary mixer prefactor. -/
theorem principal_one (k : ℕ) {i : Fin m} {v : V} (hv : v ∈ A.support i) :
    principal A γ ω k i {v} =
      Real.cos (2*angle k)^((A.support i).card-1) * Real.sin (2*angle k) *
        (2*γ*A.amplitude i (ω i)^2) *
        uniformCube.expect (fun x => (plane A γ (A.atSite v) ω x).re) := by
  have h : i ∈ A.atSite v := by simp [Drive.atSite,hv]
  rw [principal,Drive.single,ite_eq_left h,tangent_self]
  let c := Real.cos (2*angle k)^((A.support i).card-1) * Real.sin (2*angle k)
  have e (x : V → Bool) :
      (weight (angle k) (A.support i) {v} * plane A γ (A.atSite v) ω x * Complex.I).re =
        c * (plane A γ (A.atSite v) ω x).re := by
    rw [weight,Finset.card_singleton,pow_one]
    simp only [c,← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
    ring
  rw [funext e,Avg.mul]
  unfold c
  ring

/-- Lower bound from any single incident vertex. -/
theorem singleton_gain (ha : A.bounded) (hi : Function.Injective A.support)
    (hd : A.degree D) (hs : D*γ^2 ≤ 1) (hγ : 0 ≤ γ)
    {i : Fin m} (hw : (A.support i).card ≤ k) {v : V} (hv : v ∈ A.support i) :
    (1/2:ℝ)^k * Real.sin (2*angle k) * (γ*A.amplitude i (ω i)^2) ≤
      principal A γ ω k i {v} := by
  rw [principal_one A γ ω k hv]
  have hcard : ((A.atSite v).card : ℝ) ≤ D := by exact_mod_cast hd v
  have he := half A γ (A.atSite v) ω ha hi hγ
    ((mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans hs)
  have hc := cosine_power (show (A.support i).card - 1 ≤ k by omega)
  have hsin := (mixer_bounds k).2.1
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hsin.le)
    (show 0 ≤ 2*γ*A.amplitude i (ω i)^2 by positivity)
  have l := mul_le_mul h he (by norm_num) ((by positivity :
    0 ≤ (1/2:ℝ)^k * Real.sin (2*angle k) * (2*γ*A.amplitude i (ω i)^2)).trans h)
  exact le_trans (by apply le_of_eq; ring) l

end Qatlib.Papers.QAOACSP16.MainResults.Boundary
