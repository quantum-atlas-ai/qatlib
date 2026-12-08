/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Tactic.Abel

/-!
# Relative addresses for two streamed populations

[BastidaZamoraEtAl2026], Eqs. (15)–(16) and Appendix A. Periodic lattice
coordinates form an additive commutative group, including products of cyclic
groups. The result describes the basis permutation before gate synthesis.
[Source](https://arxiv.org/abs/2511.13072v3).
-/

@[expose] public section

namespace Qatlib.Papers.LocalQLBM26.MainResults

variable {G : Type*} [AddCommGroup G]

/-- A pair of positions represented by the first site and the displacement. -/
def relativeAddress : (G × G) ≃ (G × G) where
  toFun p := (p.1, p.2 - p.1)
  invFun p := (p.1, p.2 + p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- A collision of two populations at one site is selected by zero displacement. -/
theorem relative_address_diagonal (x y : G) :
    (relativeAddress (x,y)).2 = 0 ↔ y = x := sub_eq_zero

/-- Streaming the original populations and changing basis equals a shift of the
base site by the first velocity and of the displacement by their difference. -/
theorem relative_address_stream (x y u v : G) :
    relativeAddress (x+u, y+v) =
      ((relativeAddress (x,y)).1 + u, (relativeAddress (x,y)).2 + (v-u)) := by
  apply Prod.ext
  · rfl
  · change (y+v)-(x+u) = y-x+(v-u)
    abel

end Qatlib.Papers.LocalQLBM26.MainResults
