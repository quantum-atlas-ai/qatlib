/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The unique extension on the ambient Hilbert space
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
variable {w u : Test δ} {a b : ℝ}

/-- The ambient Hilbert space is the completion of all smooth
compactly supported packets with the concrete L² norm. -/
abbrev Ambient := Completion Packet

/-- Include the punctured test functions without changing their norm. -/
def includeTest (δ : ℝ) : Test δ →ₗ[ℂ] Ambient :=
  Completion.toComplₗᵢ.toLinearMap.comp (domain δ).subtype

/-- The common domain is dense in the ambient physical space. -/
theorem ambient_dense (hd : 0 < δ) : DenseRange (includeTest δ) :=
  Completion.denseRange_coe.comp (dense hd) (Completion.continuous_coe Packet)

/-- A unitary on the punctured test space acts on all of
the ambient Hilbert space by unique continuous extension. -/
def lift (hd : 0 < δ) (G : Gate (Test δ)) : Gate Ambient :=
  G.toLinearEquiv.extendOfIsometry (includeTest δ) (includeTest δ)
    (ambient_dense hd) (ambient_dense hd) (fun v => by
      change ‖((G v).val : Ambient)‖ = ‖(v.val : Ambient)‖
      rw [Completion.norm_coe,Completion.norm_coe]
      exact G.norm_map v)

/-- Extension agrees with the test action on every test. -/
theorem lift_test (hd : 0 < δ) (G : Gate (Test δ)) (w : Test δ) :
    lift hd G (w.val : Ambient) = ((G w).val : Ambient) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ w

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
