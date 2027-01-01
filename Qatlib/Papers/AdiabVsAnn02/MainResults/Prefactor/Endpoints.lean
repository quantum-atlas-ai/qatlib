/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Corridor
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Propagation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Only a bounded phase-integral error at the two displaced endpoints
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

open Real Coherent Tunneling Triple ActionRate Filter
open StrongField (clip)
open Tracking (position factor scale)
open scoped Topology

variable {n i j k q : ℕ} {s t u v a b c r θ φ : ℝ}
  {x : ℕ → ℝ} {l : Filter ℕ} {U : Ultrafilter ℕ}
  {I J P : ℕ → ℕ} {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}

variable {L d σ H : ℝ}

/-- Constant loss in the exponent from moving one turning point to
the rounded endpoint of the lattice corridor. -/
def endpointLoss (L H : ℝ) := L*(2*L+2)^2*H

/-- Moving a primitive endpoint by the indicated number of smoothing
lengths costs only a constant in lattice units. -/
theorem endpoint_price (ht : t < 1) (hc : Admissible a b c)
    (hr : Regularity q t a b c L) (h : Scale H n d) (hu : position n i ∈ band c)
    (hv : v ∈ band c) (hb : Best q t v) (he : |position n i-v| ≤ (2*L+2)*d) :
    |travel q t a b d (-1) n i-n*primitive q t v| ≤ 4*H*log n+endpointLoss L H := by
  have hp := hr.quadratic ht hc.1 hv hu hb
  have hh := hp.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) he 2) hr.pos.le)
  apply (abs_sub_le _ _ _).trans
  apply add_le_add (travel_loss q t h (show |(-1:ℝ)| = 1 by norm_num) hc hu)
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq
  rw [endpointLoss,← h.cancel]
  ring

/-- Rounding the action median to either of the neighboring sites
has an O(1) cost in the unperturbed phase exponent. -/
theorem median_price (ht : t < 1) (hc : Admissible a b c)
    (hr : Regularity q t a b c L) (h : Scale H n d) (hu : position n i ∈ band c)
    (hv : v ∈ band c) (he : |position n i-v| ≤ 1/n) :
    |travel q t a b d (-1) n i-n*primitive q t v| ≤ 4*H*log n+L := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := h.1;omega)
  have hh := (hr.integral ht hc.1 hv hu).trans (mul_le_mul_of_nonneg_left he hr.pos.le)
  apply (abs_sub_le _ _ _).trans
  apply add_le_add (travel_loss q t h (show |(-1:ℝ)| = 1 by norm_num) hc hu)
  rw [← mul_sub,abs_mul,abs_of_nonneg hn.le]
  apply (mul_le_mul_of_nonneg_left hh hn.le).trans_eq
  field_simp

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
