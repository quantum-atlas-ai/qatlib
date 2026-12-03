/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Init.Data.Int.Lemmas
import Lean.Elab.Tactic.Omega

/-!
# Commuting integer differences

Three commuting shifts on an arbitrary index type give forward difference operators on integer
fields. Expanding the component differences shows that the discrete divergence of a curl vanishes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Concepts.DiscreteCalc.CommutingDiff

/-- The integer incidence differential on a periodic coordinate shift. -/
def diff {V : Type} (shift : V → V) (f : V → Int) (i : V) : Int :=
  f (shift i) - f i

/-- Integer curl applied after quantizing a potential in fixed-point units. -/
def curl {V : Type} (x y z : V → V) (a b c : V → Int) :
    (V → Int) × (V → Int) × (V → Int) :=
  (fun i => diff y c i - diff z b i,
   fun i => diff z a i - diff x c i,
   fun i => diff x b i - diff y a i)

/-- Exact integer divergence in the same cochain convention. -/
def div {V : Type} (x y z : V → V)
    (field : (V → Int) × (V → Int) × (V → Int)) (i : V) : Int :=
  diff x field.1 i + diff y field.2.1 i + diff z field.2.2 i

/-- Quantizing the potential preserves exact zero divergence of the
    reconstructed source whenever the three grid shifts commute. -/
theorem div_curl {V : Type} (x y z : V → V) (a b c : V → Int)
    (hxy : ∀ i, y (x i) = x (y i)) (hxz : ∀ i, z (x i) = x (z i))
    (hyz : ∀ i, z (y i) = y (z i)) (i : V) :
    div x y z (curl x y z a b c) i = 0 := by
  simp only [div, curl, diff, hxy, hxz, hyz]
  omega

end Qatlib.Concepts.DiscreteCalc.CommutingDiff
