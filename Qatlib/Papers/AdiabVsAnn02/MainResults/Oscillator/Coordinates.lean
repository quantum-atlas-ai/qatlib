/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Slopes
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Scales
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Potential
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact critical scaling of the corrected potential
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}

/-- Mesh size in the scaled layer coordinate. -/
def mesh (n : ℕ) := core n^2

/-- The signed layer coordinate, increasing with the ordinary Hamming weight. -/
def point (n i : ℕ) := (center-pos n i)/core n

/-- Detuning in units of the time window. -/
def offset (n : ℕ) (s : ℝ) := (s-critical)/mesh n

/-- Reference energy subtracted before taking the oscillator limit. -/
def baseline (n : ℕ) (s : ℝ) := N n*bottom s (reference s)+shift s center

/-- Family of squares indexed by the field and by the local layer coordinate. -/
def localModel (s u α x : ℝ) :=
  multiple s u*(factor u rootAtSplit^2*x^2+detuning s u*α)^2-tilt s u*x

/-- The limiting scalar quartic including the field detuning and the asymmetric tilt. -/
def potential (α x : ℝ) := localModel critical center α x

/-- Limiting coefficient of the kinetic energy. -/
def kineticRate := (1-critical)/2*span center

/-- The limiting kinetic energy is nondegenerate. -/
theorem kinetic_pos : 0 < kineticRate :=
  mul_pos (half_pos (sub_pos.mpr split_in.2)) (span_pos center_in)

/-- Each mesh size is strictly positive. -/
theorem mesh_pos (n : ℕ) : 0 < mesh n := sq_pos_of_pos (core_pos _)

/-- The center of the layer interval corresponds to lattice coordinate zero. -/
theorem pos_eq (n i : ℕ) : pos n i = center-core n*point n i := by
  rw [point,mul_div_cancel₀ _ (core_pos _).ne']
  ring

/-- Each layer increment is one mesh step. -/
theorem increment (n i : ℕ) : point n (i+1) = point n i+mesh n := by
  rw [point,point,pos,pos,mesh,N,Nat.cast_add,Nat.cast_one]
  have hc := core_pos n
  have he := core_cube n
  unfold N at he
  field_simp
  linarith only [he]

/-- An offset gives the exact original interpolation parameter. -/
theorem offset_eq (n : ℕ) (s : ℝ) : s = critical+mesh n*offset n s := by
  rw [offset,mul_div_cancel₀ _ (mesh_pos _).ne']
  ring

/-- The scaled corrected expansion is exactly a quartic with varying coefficients. -/
theorem expansion (hs : s ∈ Set.Ioo (0:ℝ) 1) (hi : i ≤ n) :
    (expanded n s (pos n i)-baseline n s)/core n =
      localModel s (pos n i) (offset n s) (point n i) := by
  have hu := Set.Ioo_subset_Icc_self (pos_range hi)
  have hh : pos n i-center = -core n*point n i := by linarith only [pos_eq n i]
  have ht : s-critical = core n^2*offset n s :=
    sub_eq_iff_eq_add'.mpr (offset_eq n s)
  have hr : reduced s (pos n i) =
      core n^2*(factor (pos n i) rootAtSplit^2*point n i^2+detuning s (pos n i)*offset n s) := by
    have hw := reduced_detuning s (pos n i)
    rw [reduced_split hu,ht,hh] at hw
    linarith only [hw]
  have hv := square_form hs hu
  have hz := shift_tilt hs.2 (pos n i)
  rw [hr] at hv
  rw [hh] at hz
  rw [div_eq_iff (core_pos _).ne',expanded,baseline,localModel]
  linear_combination N n * hv + hz +
    core n * multiple s (pos n i) *
    (factor (pos n i) rootAtSplit^2*point n i^2+detuning s (pos n i)*offset n s)^2 * core_cube n

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
