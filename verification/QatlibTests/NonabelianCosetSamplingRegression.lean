module

import Qatlib.Concepts.HspRecovery.NonabelianCosetSampling
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.NonabelianCosetSampling

open Qatlib.Concepts.HspRecovery.NonabelianCosetSampling
open Qatlib.Foundations.FiniteGroups.HiddenCosets (Hides)
open Qatlib.Foundations.PureStateMath

private abbrev S₃ := Equiv.Perm (Fin 3)

private def pointStabilizer : Subgroup S₃ where
  carrier := {g | g 0 = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a (b 0) = 0
    change a 0 = 0 at ha
    change b 0 = 0 at hb
    rw [hb, ha]
  inv_mem' {a} ha := by
    change a.symm 0 = 0
    change a 0 = 0 at ha
    apply a.injective
    rw [a.apply_symm_apply, ha]

private def swapLast : S₃ := Equiv.swap 1 2

private theorem pointLabel_hides : Hides pointStabilizer (fun g : S₃ => g 0) := by
  intro a b
  change a 0 = b 0 ↔ a.symm (b 0) = 0
  constructor
  · intro eq
    rw [← eq, a.symm_apply_apply]
  · intro eq
    calc
      a 0 = a (a.symm (b 0)) := congrArg a eq.symm
      _ = b 0 := a.apply_symm_apply _

private theorem swapLast_mem : swapLast ∈ pointStabilizer := by
  change swapLast 0 = 0
  decide

private theorem swapLast_not_mem_core : swapLast ∉ pointStabilizer.normalCore := by
  intro core
  let changePoint : S₃ := Equiv.swap 0 1
  have fixed := core changePoint
  change (changePoint * swapLast * changePoint⁻¹) 0 = 0 at fixed
  have moved : (changePoint * swapLast * changePoint⁻¹) 0 ≠ 0 := by decide
  exact moved fixed

example : swapLast ∈ pointStabilizer ∧ swapLast ∉ pointStabilizer.normalCore :=
  ⟨swapLast_mem, swapLast_not_mem_core⟩

example {L : Type} {f : S₃ → L} (hidden : Hides pointStabilizer f) (x : S₃) :
    quotientOracle hidden pointStabilizer.normalCore_le (x : S₃ ⧸ pointStabilizer.normalCore) =
      f x := quotientOracle_mk hidden pointStabilizer.normalCore_le x

example :
    (pointStabilizer.map (QuotientGroup.mk' pointStabilizer.normalCore)).normalCore = ⊥ :=
  normalCore_map_normalCore pointStabilizer

noncomputable section

local instance : Fintype pointStabilizer := Fintype.ofFinite _

example : Normalized (postselectedAmplitude (fun g : S₃ => g 0) pointStabilizer swapLast) :=
  postselectedAmplitude_normalized pointLabel_hides swapLast

example : ¬ ∀ u x : S₃, ‖cosetAmplitude pointStabilizer u (swapLast * x)‖ ^ 2 =
    ‖cosetAmplitude pointStabilizer u x‖ ^ 2 :=
  fun invariant =>
    swapLast_not_mem_core ((normalCore_iff_basis_mass_invariant pointStabilizer swapLast).2
      invariant)

end

end QatlibTests.NonabelianCosetSampling
