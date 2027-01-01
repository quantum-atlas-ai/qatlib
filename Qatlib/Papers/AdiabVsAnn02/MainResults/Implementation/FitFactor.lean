/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.FitPhysical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Shifted forms of the rational spectral tests at variable penalty

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Coherent Tunneling
variable {n m i j k q : ℕ} {a b c d s t x y z u v r p h l g ε δ : ℝ}

namespace TripleFit

open Inertia
namespace Test

variable (T : Test q n)

/-- The unit triangular elimination transform. -/
def ratio (i : Fin n) := T.units.bond i/T.pivot i.castSucc

private theorem relation (h : T.check = true) (i : Fin n) :
    (T.diag i.succ:ℝ) = T.pivot i.succ+T.pivot i.castSucc*T.ratio i^2 := by
  rw [T.pivot_step h,← T.bond_sq h,ratio]
  change (T.diag (i.val+1):ℝ) = _
  field_simp [T.pivot_ne h i.castSucc]
  ring

/-- On every vector, complete the squares in the exact physical form. -/
theorem factorization (hb : 0 < T.b) (h : T.check = true) (v : Fin (n+1) → ℝ) :
    T.units.scale*Inertia.excess (symH q n T.units.time) T.units.level v =
      Inertia.diagonal T.pivot (eliminate T.ratio v) := by
  rw [← scaled T hb h]
  refine complete _ _ _ _ (T.pivot_zero h).symm (T.relation h) ?_ v
  intro i
  rw [ratio,mul_div_cancel₀ _ (T.pivot_ne h i.castSucc)]

/-- Monotonicity of the rescaling in both directions. -/
theorem excess_sign (hb : 0 < T.b) (h : T.check = true) (v : Fin (n+1) → ℝ) :
    0 ≤ Inertia.excess (symH q n T.units.time) T.units.level v ↔
      0 ≤ Inertia.diagonal T.pivot (eliminate T.ratio v) := by
  rw [← T.factorization hb h]
  exact (mul_nonneg_iff_of_pos_left (T.units.positive hb)).symm

/-- Strict negative witnesses are preserved under rescaling. -/
theorem witness (hb : 0 < T.b) (h : T.check = true) {v : Fin (n+1) → ℝ}
    (hv : Inertia.diagonal T.pivot (eliminate T.ratio v) < 0) :
    Inertia.excess (symH q n T.units.time) T.units.level v < 0 :=
  lt_of_not_ge fun he => hv.not_ge ((T.excess_sign hb h v).mp he)

end Test

end TripleFit

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
