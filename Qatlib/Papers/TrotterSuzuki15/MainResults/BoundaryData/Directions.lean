/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.Transform
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unitary completions produce the prescribed Schwartz derivative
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


variable {A : Operator (Wave 1)}

/-- The incoming Cayley coordinate of a smooth state. -/
def incoming (A : Operator (Wave 1)) : Wave 1 →ₗ[ℂ] H₁ :=
  (2:ℂ)⁻¹ • (inclusion 1 - (inclusion 1).comp A)

/-- The outgoing coordinate, with the overall sign selected
so that the difference recovers the original state. -/
def outgoing (A : Operator (Wave 1)) : Wave 1 →ₗ[ℂ] H₁ :=
  -(2:ℂ)⁻¹ • (inclusion 1 + (inclusion 1).comp A)

/-- Recovery of the state from the two Cayley coordinates. -/
theorem difference (A : Operator (Wave 1)) (f : Wave 1) :
    incoming A f - outgoing A f = inclusion 1 f := by
  rw [incoming,outgoing,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,LinearMap.add_apply]
  module

/-- Recovery of the infinitesimal action from the same pair. -/
theorem negative_sum (A : Operator (Wave 1)) (f : Wave 1) :
    -(incoming A f + outgoing A f) = inclusion 1 (A f) := by
  rw [incoming,outgoing,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply]
  module

/-- A unitary completion of the prescribed relation between
the two smooth coordinates. -/
def Extends (A : Operator (Wave 1)) (G : Gate H₁) :=
  ∀ f : Wave 1, G (incoming A f) = outgoing A f

/-- Every completion has dense difference range. -/
theorem Extends.dense (h : Extends A G) : DenseRange (fun u : H₁ => u - G u) := by
  refine (Coupled.Schrodinger.dense 1).mono ?_
  rintro _ ⟨f,rfl⟩
  exact ⟨incoming A f,by dsimp only;rw [h f,difference]⟩

/-- A completion integrates the specified derivative on the
entire Schwartz space, with no boundary value prescribed on
additional states. -/
theorem Extends.integrate (h : Extends A G) :
    ∃ U, Solves A U ∧ Generates G U := by
  obtain ⟨V,hv⟩ := generated h.dense
  refine ⟨V,⟨hv.1,hv.2.1,fun f => ?_⟩,hv⟩
  have hh := hv.2.2 (incoming A f)
  rwa [h f,difference,negative_sum] at hh

/-- For a skew operator on Schwartz waves the two coordinates
have equal norms before completing the partial isometry. -/
theorem equal_norm (ha : Skew A) (f : Wave 1) : ‖outgoing A f‖ = ‖incoming A f‖ := by
  have hx : RCLike.re (inner ℂ (inclusion 1 f) (inclusion 1 (A f))) = 0 := by
    change RCLike.re (inner ℂ f (A f)) = 0
    have he := congrArg RCLike.re (ha f f)
    rw [map_neg,inner_re_symm (A f) f] at he
    linarith
  rw [incoming,outgoing,LinearMap.smul_apply,LinearMap.smul_apply,norm_smul,norm_smul,
    norm_neg,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply]
  congr 1
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),@norm_add_sq ℂ,@norm_sub_sq ℂ,hx]
  ring

end Cayley

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
