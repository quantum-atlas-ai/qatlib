/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ReturnSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Symmetrizing the singular angular resolvent

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

open MeasureTheory

/-- Half the sum of the two opposite resolvents in directions X and −X.
For γ fixed in the search Hamiltonian these integrals involve only the
kinetic lattice and carry the factor (2d)^p. -/
def evenResolvent (p : ℕ) (z : Torus d) :=
  ((2:ℝ)*d)^p / 2 * ((band z)⁻¹ ^ p + (band ((-1 : Torus d) * z))⁻¹ ^ p)

/-- The weighted average with a translated copy has the same integral
as the function times the weight. -/
theorem translated_average (a : Torus d) {f : Torus d → ℝ}
    (hi : Integrable f (angular d)) (c : ℝ) :
    Integrable (fun z => c / 2 * (f z + f (a*z))) (angular d) ∧
    (∫ z, c / 2 * (f z + f (a*z)) ∂angular d) = c * ∫ z, f z ∂angular d := by
  have hj : Integrable (fun z => f (a*z)) (angular d) :=
    (measurePreserving_mul_left (angular d) a).integrable_comp_of_integrable hi
  have hs : Integrable (fun z => f z + f (a*z)) (angular d) := hi.add hj
  refine ⟨hs.const_mul (c/2),?_⟩
  rw [integral_const_mul,integral_add hi hj,integral_mul_left_eq_self]
  ring

/-- The odd-frequency projection cancels under a half turn. -/
theorem evenResolvent_integral (hp : 0 < p) (hd : 2*p < d) :
    Integrable (evenResolvent (d:=d) p) (angular d) ∧
    (∫ z : Torus d, evenResolvent p z ∂angular d) = ((2:ℝ)*d)^p * powerIntegral d p :=
  translated_average (-1) (power_integrable hp hd) (((2:ℝ)*d)^p)

variable [NeZero d]

/-- The symbol is strictly inside the interval except on two null sets. -/
theorem walkSquare_strict (d : ℕ) [NeZero d] : ∀ᵐ z ∂angular d, walkSquare z < 1 := by
  have h := (measurePreserving_mul_left (angular d) (-1)).quasiMeasurePreserving.ae
    (band_ae_pos d)
  filter_upwards [band_ae_pos d,h] with z hz hu
  change 0 < band ((-1 : Torus d) * z) at hu
  rw [walk_dispersion] at hz hu
  rw [walkSymbol_flip] at hu
  have h1 := pos_of_mul_pos_right hz (by positivity)
  have h2 := pos_of_mul_pos_right hu (by positivity)
  unfold walkSquare
  nlinarith [mul_pos h1 h2]

/-- The symmetrized first inverse power is a geometric kernel in X². -/
theorem evenResolvent_one {z : Torus d} (hz : walkSquare z < 1) :
    evenResolvent 1 z = (1 - walkSquare z)⁻¹ := by
  have h : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  unfold walkSquare at hz ⊢
  have h₁ : 0 < 1 - walkSymbol z := by nlinarith
  have h₂ : 0 < 1 + walkSymbol z := by nlinarith
  have h₃ : 0 < 1 - walkSymbol z ^ 2 := by linarith
  rw [evenResolvent,walk_dispersion,walk_dispersion,walkSymbol_flip,sub_neg_eq_add]
  field_simp
  ring

/-- The symmetrized second inverse power is the weighted geometric kernel. -/
theorem evenResolvent_two {z : Torus d} (hz : walkSquare z < 1) :
    evenResolvent 2 z = (1 + walkSquare z) / (1 - walkSquare z)^2 := by
  have h : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  unfold walkSquare at hz ⊢
  have h₁ : 0 < 1 - walkSymbol z := by nlinarith
  have h₂ : 0 < 1 + walkSymbol z := by nlinarith
  have h₃ : 0 < 1 - walkSymbol z ^ 2 := by linarith
  rw [evenResolvent,walk_dispersion,walk_dispersion,walkSymbol_flip,sub_neg_eq_add]
  field_simp
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
