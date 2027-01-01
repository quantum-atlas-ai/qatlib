/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest.Location
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A two-sided displacement for every optimizing finite Hamiltonian

These finite Hermite tests concern the coefficient in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m : ℕ} {a b c d x y z h t : ℝ}
variable {f g : ℕ → ℝ} {P Q : Digits} {A B E F D J : ℤ}
variable {v w : List ℤ} {q : Bool}

open Bifurcation

/-- The change of units between the actual offset mesh and the natural
inverse two-thirds power tends to one. -/
theorem mesh_limit :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*mesh n) atTop (𝓝 1) := by
  have he := change_size.pow 2
  rw [one_pow] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  change ((n:ℝ)^(1/3:ℝ)*Critical.core n)^2 = (n:ℝ)^(2/3:ℝ)*mesh n
  rw [mul_pow,Oscillator.mesh]
  congr 1
  rw [← rpow_natCast,← rpow_mul (Nat.cast_nonneg _)]
  norm_num

/-- At every sufficiently large size, all minimizing interpolation
parameters occur strictly before the bifurcation. The scaled distances
are between 0.09294 and 0.09304, uniformly over choices of minimizer. -/
theorem physical_displacement :
    ∀ᶠ n : ℕ in atTop, ∀ s, optimal n s →
      (n:ℝ)^(2/3:ℝ)*(critical-s) ∈ Set.Ioo (0.09294:ℝ) 0.09304 := by
  have ht := mesh_limit.eventually (Ioo_mem_nhds
    (by norm_num : (0.999999:ℝ) < 1) (by norm_num : (1:ℝ) < 1.000001))
  filter_upwards [minimizing_offsets,ht] with n hn hu
  intro s hs
  obtain ⟨ha,hb⟩ := hn s hs
  change (n:ℝ)^(2/3:ℝ)*mesh n ∈ Set.Ioo (0.999999:ℝ) 1.000001 at hu
  have hp : 0 < -offset n s := by linarith only [hb]
  have hx : (n:ℝ)^(2/3:ℝ)*(critical-s) =
      (n:ℝ)^(2/3:ℝ)*mesh n*(-offset n s) := by
    have hv := mesh_pos n
    rw [offset]
    field_simp
    ring
  rw [hx]
  constructor
  · linarith only [hb,mul_lt_mul_of_pos_right hu.1 hp]
  linarith only [ha,mul_lt_mul_of_pos_right hu.2 hp]

/-- In particular the bifurcation time itself is eventually excluded. -/
theorem before_split :
    ∀ᶠ n : ℕ in atTop, ∀ s, optimal n s → s < critical := by
  filter_upwards [minimizing_offsets] with n hn
  intro s hs
  have he : offset n s < 0 := by linarith only [(hn s hs).2]
  rw [offset,div_lt_iff₀ (mesh_pos n),zero_mul,sub_neg] at he
  exact he

end Qatlib.Papers.AdiabVsAnn02.MainResults.SectionTest
