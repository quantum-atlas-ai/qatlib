/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Conjugation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Existence of a physical target for every real monomial
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData

open Filter Set
open scoped Topology ContDiff
variable {d n : ℕ} {R x y : ℝ}
open DomainFlow DomainFlow.Gauge MeasureTheory
open Coupled.Schrodinger
open Anharmonic Anharmonic.EvenPower
variable {U : ℝ → Gate (Hilbert 1)} {z : ℕ → Hilbert 1}
open Symplectic SourceTermCount
variable {k m : ℕ} {C t ε : ℝ}
open EvenCore
variable {q : ℕ} {z : Hilbert 1}


namespace Cayley
local notation "H₁" => Hilbert 1
variable {u v w : H₁} {G F : Gate H₁}
local notation "D₁" => Coupled.Schrodinger.derivative (M := 1) 0
local notation "X₁" => Coupled.Schrodinger.position (M := 1) 0
local notation "P₁" => Coupled.Schrodinger.momentum (M := 1) 0
open scoped ComplexConjugate


/-- The true kinetic-plus-monomial direction is skew on
Schwartz functions for every natural degree. -/
theorem direction_skew (q : ℕ) : Skew (generators q).sum := by
  intro f g
  have hc := Coupled.Schrodinger.canonical 1
  rw [sum_generators,LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,
    inner_smul_right,LinearMap.add_apply,LinearMap.add_apply,inner_add_left,inner_add_right,
    symmetric_power (hc.momentum 0),symmetric_power (hc.position 0),map_div₀,map_neg,
    Complex.conj_I,map_ofNat]
  ring

/-- Complex conjugation interchanges the two prescribed
partial-isometry ranges up to a scalar sign. -/
theorem mirror_coordinates (q : ℕ) (f : Wave 1) :
    star (incoming (generators q).sum f) = -outgoing (generators q).sum (mirror f) := by
  have ha (A : Operator (Wave 1)) : incoming A f = inclusion 1 ((2:ℂ)⁻¹ • (f-A f)) := by
    rw [incoming,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,map_smul,map_sub]
  have hb (A : Operator (Wave 1)) :
      -outgoing A (mirror f) = inclusion 1 ((2:ℂ)⁻¹ • (mirror f + A (mirror f))) := by
    rw [outgoing,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,map_smul,map_add,
      neg_smul,neg_neg]
  have he : (generators q).sum (mirror f) = -mirror ((generators q).sum f) := by
    rw [mirror_direction,neg_neg]
  rw [ha,hb,mirror_inclusion,he,← sub_eq_add_neg]
  apply congrArg (inclusion 1)
  apply Wave.ext
  intro x
  rw [mirror_eval,Coupled.Schrodinger.complex_eval,Coupled.Schrodinger.sub_eval,
    map_mul,map_inv₀,map_ofNat,map_sub,Coupled.Schrodinger.complex_eval]
  rfl

/-- Every real monomial direction admits a unitary completion
of its prescribed Cayley relation. -/
theorem completion (q : ℕ) : ∃ G, Extends (generators q).sum G := by
  obtain ⟨ι,e,h⟩ := complement (incoming (generators q).sum)
  have hh : Fills (outgoing (generators q).sum) (fun i => star (e i)) :=
    h.mirror mirror_inner (fun _ => star_star _) (fun f => ⟨_,mirror_coordinates q f⟩)
      (fun f => ⟨mirror f,by rw [mirror_coordinates,mirror_twice]⟩)
  exact h.extend hh (equal_norm (direction_skew q))

/-- Existence of an actual physical sum group for every
monomial potential, including odd powers. The conclusion
makes no uniqueness assertion. -/
theorem physical_exists (q : ℕ) : ∃ U, Solves (generators q).sum U := by
  obtain ⟨_,h⟩ := completion q
  obtain ⟨U,hu,_⟩ := h.integrate
  exact ⟨U,hu⟩

end Cayley

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
