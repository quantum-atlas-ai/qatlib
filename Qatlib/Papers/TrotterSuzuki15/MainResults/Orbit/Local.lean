/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit.Coefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An arc estimate for the coupled family

We study the fixed-state version of the product estimate (5) in [TrotterSuzuki15].
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory DomainFlow
open UniformSpace Filter Set
open scoped Topology InnerProductSpace

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {J : Type} [Fintype J] {H : J → Operator D} {U : ℝ → Gate (Completion D)}
variable {A B X Y : Operator D} {v w : D} {z : ℝ → D} {t x y a b C M h : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- On each arc already known to be bounded, the finite graph height
can grow at most linearly in the product of arc length and arc bound. -/
theorem local_bound (hU : Generated X U) (hz : Along U v z (uIcc x y))
    (hh : ∀ i, Testable (H i)) {K : ℝ} (hk : 0 ≤ K)
    (he : ∀ w, gauge X (fun i => ad X (H i)) w ≤ K * gauge X H w)
    (hm : 0 ≤ M) (hb : ∀ t ∈ uIcc x y, gauge X H (z t) ≤ M) :
    gauge X H (z y) ≤ gauge X H (z x) + K * M * dist x y := by
  have hi (t) (ht : t ∈ uIcc x y) :=
    (gauge_le (mul_nonneg hk hm)).mp
      ((he (z t)).trans (mul_le_mul_of_nonneg_left (hb t ht) hk))
  have h (i : J) : Bounds X (H i) z x y M (K*M) := {
    val s hs := ((gauge_le hm).mp (hb s hs)).1 i
    gen s hs := ((gauge_le hm).mp (hb s hs)).2 i
    bracket s hs := (hi s hs).1 i
    higher s hs := (hi s hs).2 i }
  have hn := nonneg X H (z x)
  have h₀ := (gauge_le hn).mp (le_refl (gauge X H (z x)))
  refine (gauge_le (by positivity)).mpr ⟨?_,?_⟩
  · intro i
    exact ((h i).value hU hz (hh i)).trans (add_le_add_left (h₀.1 i) _)
  · intro i
    exact ((h i).graph hU hz (hh i)).trans (add_le_add_left (h₀.2 i) _)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Orbit
