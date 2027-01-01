/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData.CayleyLimit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common unitary evolution determines a unique transform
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
variable {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable {u v w : H₁} {G F : Gate H₁}


/-- The transform is uniquely determined by the resulting
unitary group. Different transforms therefore give genuinely
different evolutions. -/
theorem Generates.unique {V : ℝ → Gate H₁} (hg : Generates G V) (hf : Generates F V) :
    G = F := by
  have h (a b : H₁) : inner ℂ (G a) (F b) = inner ℂ a b := by
    have hd := (hg.2.2 a).inner ℂ (hf.2.2 b)
    simp only [hg.1,LinearIsometryEquiv.inner_map_map] at hd
    have he := hd.unique (hasDerivAt_const 0 _)
    simp only [inner_neg_left,inner_neg_right,inner_add_left,inner_add_right,inner_sub_left,
      inner_sub_right] at he
    linear_combination he / 2
  apply LinearIsometryEquiv.ext
  intro a
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  obtain ⟨b,hb⟩ := F.surjective (G a - F a)
  have he : inner ℂ (G a - F a) (F b) = 0 := by
    rw [inner_sub_left,h,LinearIsometryEquiv.inner_map_map,sub_self]
  rwa [hb] at he

end Cayley

end Qatlib.Papers.TrotterSuzuki15.MainResults.BoundaryData
