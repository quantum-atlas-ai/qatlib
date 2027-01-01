/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quadratic remainders under inversion and nonsingular square roots

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}

/-- The reciprocal formula has a single variable denominator after
factoring the expansion of the unscaled field. -/
theorem Jet.inv (h : Jet H a b) (ha : 0 < a) (hc : 0 < C)
    (hv : ∀ᶠ n in atTop, ∀ i, i ≤ n → C ≤ H n i) :
    Jet (fun n i => (H n i)⁻¹) a⁻¹ (-b/a^2) := by
  have hp := (distance_spread.mul h.linear).left b
  unfold Jet at *
  have hh := (((h.left (-a)).add hp).ratio hc hv).right (a^2)⁻¹
  refine hh.congr ?_
  filter_upwards [hv] with n hn i hi
  have he := hc.trans_le (hn i hi)
  field_simp
  ring

/-- The square-root change can first be bounded by its exact divided difference. -/
theorem Jet.root_linear (h : Jet H a b) (ha : 0 < a)
    (hv : ∀ᶠ n in atTop, ∀ i, i ≤ n → 0 ≤ H n i) :
    Spread 1 (fun n i => √(H n i)-√a) := by
  have hp := sqrt_pos.mpr ha
  have ht : ∀ᶠ n in atTop, ∀ i, i ≤ n → √a ≤ √(H n i)+√a :=
    Eventually.of_forall fun _ _ _ => le_add_of_nonneg_left (sqrt_nonneg _)
  refine (h.linear.ratio hp ht).congr ?_
  filter_upwards [hv] with n hn i hi
  rw [div_eq_iff (add_pos_of_nonneg_of_pos (sqrt_nonneg _) hp).ne',mul_comm,← sq_sub_sq,
    sq_sqrt (hn i hi),sq_sqrt ha.le]

/-- Only the square root at the expansion point must be positive. Values
at distant physical sites are allowed to vanish. -/
theorem Jet.sqrt (h : Jet H a b) (ha : 0 < a)
    (hv : ∀ᶠ n in atTop, ∀ i, i ≤ n → 0 ≤ H n i) :
    Jet (fun n i => √(H n i)) (√a) (b/(2*√a)) := by
  have he := h.root_linear ha hv
  unfold Jet at *
  refine ((h.sub (he.mul he)).right (2*√a)⁻¹).congr ?_
  filter_upwards [hv] with n hn i hi
  have hp := sqrt_pos.mpr ha
  field_simp
  linarith only [sq_sqrt (hn i hi),sq_sqrt ha.le]

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
