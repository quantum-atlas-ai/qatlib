/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.Minmax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A midpoint test for the first two levels of a real symmetric matrix

How Powerful is Adiabatic Quantum Computation?, arXiv:quant-ph/0206003v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabPower02.MainResults.Physical

open Qatlib.Papers.AdiabPower02.MainResults
open Matrix Qatlib.Papers.UnstrRandom10.MainResults.Physical
variable {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

namespace Crossing

/-- The projection of the residual onto an eigenvector equals the spectral
offset multiplied by the trial amplitude. -/
theorem component (h : A.IsHermitian) (v : V → ℝ) (E : ℝ) (i : V) :
    (A *ᵥ v - E • v) ⬝ᵥ mode h i = (h.eigenvalues i - E) * (v ⬝ᵥ mode h i) := by
  rw [sub_dotProduct, smul_dotProduct, dotProduct_comm (A *ᵥ v),
    move h, mode_action, dotProduct_smul, smul_eq_mul, smul_eq_mul, sub_mul]

/-- A residual small in squared norm forces a nearby eigenvalue, expressed here
as a lower bound assuming all energy offsets are large. -/
theorem distance (h : A.IsHermitian) (v : V → ℝ) (hv : v ⬝ᵥ v = 1) (E r : ℝ)
    (hd : ∀ i, r^2 ≤ (h.eigenvalues i - E)^2) :
    r^2 ≤ (A *ᵥ v - E • v) ⬝ᵥ (A *ᵥ v - E • v) := by
  conv_lhs => rw [← mul_one (r^2), ← hv, ← mode_mass h v]
  rw [Finset.mul_sum, ← mode_mass h (A *ᵥ v - E • v)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [component, mul_pow]
  exact mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)

/-- At the midpoint, an approximate eigenvector suffices to bound the ordered
gap. No choice of eigenvectors continuous in time is required. -/
theorem midpoint [Nonempty V] (h : A.IsHermitian) (v : V → ℝ)
    (hv : v ⬝ᵥ v = 1) {E r : ℝ} (he : low h + second h = 2*E) (hr : 0 ≤ r)
    (hb : (A *ᵥ v - E • v) ⬝ᵥ (A *ᵥ v - E • v) ≤ r^2) :
    second h - low h ≤ 2*r := by
  have hw := low_le h (nextIndex V)
  change low h ≤ second h at hw
  have hd : ((second h - low h)/2)^2 ≤ r^2 := by
    refine (distance h v hv E _ ?_).trans hb
    intro i
    by_cases hi : i = bottomIndex V
    · rw [hi, show h.eigenvalues (bottomIndex V) - E = -((second h-low h)/2) by
        change low h - E = _
        linarith, neg_sq]
    exact pow_le_pow_left₀ (by linarith) (by linarith [second_le h i hi]) 2
  nlinarith

end Crossing

end Qatlib.Papers.AdiabPower02.MainResults.Physical
