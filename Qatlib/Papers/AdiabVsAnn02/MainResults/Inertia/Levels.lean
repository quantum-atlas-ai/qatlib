/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Factor
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The signs determine bounds on the first two ordered energies

Both upper tests are strict. Each lower test supplies a variational
bound on the whole space or a codimension-one subspace, so no
assumption about the multiplicity of either level is needed.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

open Coherent Tunneling QuantumSpike Matrix Finset

namespace Test

variable {n : ℕ} (C : Test n) (hb : 0 < C.b) (h : C.Accepted)

private theorem positive_at (h' : C.Accepted) (i : Fin (n+1)) (hi : C.negative i = false) :
    0 < C.pivot i := by simpa only [hi,Bool.false_eq_true,ite_false] using C.pivot_sign h' i

private theorem negative_at (h' : C.Accepted) (i : Fin (n+1)) (hi : C.negative i = true) :
    C.pivot i < 0 := by simpa only [hi,ite_true] using C.pivot_sign h' i

include hb h

/-- With no negative pivots, the threshold is a lower bound on every
normalized energy. -/
theorem low (ha : ∀ i : Fin (n+1), C.negative i = false)
    {u : Fin (n+1) → ℝ} (hu : Ground (spikeField n 1 C.time) u) :
    C.level ≤ mean u (spikeField n 1 C.time) := by
  have he := C.nonnegative hb h (x := u)
    (sum_nonneg fun i _ => mul_nonneg (C.positive_at h i (ha i)).le (sq_nonneg _))
  simpa only [excess,mass,hu.1,mul_one,sub_nonneg] using he

/-- A negative pivot strictly bounds the ground energy from above. -/
theorem one (r : Fin (n+1)) (hr : C.negative r = true)
    {u : Fin (n+1) → ℝ} (hu : Ground (spikeField n 1 C.time) u) :
    mean u (spikeField n 1 C.time) < C.level := by
  obtain ⟨x,hx⟩ := one_negative C.pivot C.ratio r (C.negative_at h r hr)
  exact first_lt hu ⟨x,C.negative_excess hb h hx⟩

/-- With at most one negative pivot, the threshold is a lower bound on
the second energy. -/
theorem next_lower (hn : 0 < n) (r : Fin (n+1))
    (hr : ∀ i : Fin (n+1), i ≠ r → C.negative i = false)
    {u : Fin (n+1) → ℝ} (hu : Ground (spikeField n 1 C.time) u) :
    C.level ≤ mean u (spikeField n 1 C.time) + spikeFieldGap n 1 C.time := by
  obtain ⟨v,hv⟩ := complement C.pivot C.ratio r (fun i hi => (C.positive_at h i (hr i hi)).le)
  exact second_level (spikeField_isHermitian n 1 C.time) (by rw [Fintype.card_fin];omega)
    v C.level (fun z hz => sub_nonneg.mp (C.nonnegative hb h (hv z hz))) hu

/-- Two negative pivots strictly bound the second energy from above. -/
theorem two (hn : 0 < n) {r s : Fin (n+1)} (hrs : r ≠ s) (hr : C.negative r = true)
    (hs : C.negative s = true) {u : Fin (n+1) → ℝ} (hu : Ground (spikeField n 1 C.time) u) :
    mean u (spikeField n 1 C.time) + spikeFieldGap n 1 C.time < C.level := by
  refine second_lt (spikeField_isHermitian n 1 C.time) (by rw [Fintype.card_fin];omega) hu ?_
  intro v
  obtain ⟨x,ho,hx⟩ := two_negative C.pivot C.ratio hrs (C.negative_at h r hr)
    (C.negative_at h s hs) v
  exact ⟨x,ho,C.negative_excess hb h hx⟩

end Test

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
