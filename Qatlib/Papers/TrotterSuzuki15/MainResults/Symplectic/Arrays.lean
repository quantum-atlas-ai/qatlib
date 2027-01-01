/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit pair of independent quadratic coefficient arrays
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace Rotation
open Schrodinger
open scoped ContDiff

/-- Two distinct mixed monomials with opposite signs give the
angular generator. -/
def rotationRow : Pair 2 → ℝ :=
  Pi.single (.inl 0,.inr 1) 1 - Pi.single (.inl 1,.inr 0) 1

/-- A single position-position monomial gives the common target. -/
def targetRow : Pair 2 → ℝ := Pi.single (.inl 0,.inl 1) 1

/-- The two coefficient arrays that specify the actual pulse
list in the general linear-combination theorem. -/
def arrays (s : ℝ) : List (Pair 2 → ℝ) := [s⁻¹ • rotationRow,targetRow - s⁻¹ • rotationRow]

/-- The active list has exactly two summands regardless of s. -/
theorem arrays_length (s : ℝ) : (arrays s).length = 2 := rfl

/-- The explicit arrays realize precisely the two operators
used in the displacement estimate. -/
theorem arrays_terms (s : ℝ) : terms (arrays s) = pair s := by
  have hr : decode (monomial 2) rotationRow = angular := by
    rw [rotationRow,map_sub,decode_single,decode_single]
    rfl
  have ht : decode (monomial 2) targetRow = cross := by
    rw [targetRow,decode_single]
    rfl
  change [decode (monomial 2) (s⁻¹ • rotationRow),
    decode (monomial 2) (targetRow - s⁻¹ • rotationRow)] = _
  rw [map_sub,map_smul,hr,ht]
  rfl

/-- The coefficient budget cannot remain bounded as the
parameter tends to zero through positive values. -/
theorem unbounded {s C : ℝ} (hs : 0 < s) (h : Bounded (arrays s) C) : s⁻¹ ≤ C := by
  have hx := h _ (List.mem_cons_self (a := s⁻¹ • rotationRow) (l := [targetRow - s⁻¹ • rotationRow]))
  let a : Pair 2 := (.inl 0,.inr 1)
  have he : |(s⁻¹ • rotationRow) a| ≤ ∑ i, |(s⁻¹ • rotationRow) i| :=
    Finset.single_le_sum (f := fun i => |(s⁻¹ • rotationRow) i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have ha : rotationRow a = 1 := by norm_num [rotationRow,a,Pi.single_apply]
  rw [Pi.smul_apply,smul_eq_mul,ha,mul_one,abs_of_pos (inv_pos.mpr hs)] at he
  exact he.trans hx

/-- The two operators are linearly independent over the reals
for every positive parameter, despite their near cancellation. -/
theorem independent {s : ℝ} (hs : 0 < s) (a b : ℝ)
    (h : a • (s⁻¹ • angular) + b • (cross - s⁻¹ • angular) = 0) :
    a = 0 ∧ b = 0 := by
  have hn : angular ≠ 0 := by
    intro hz
    have he := angular_bracket
    rw [hz,map_zero,eq_neg_iff_add_eq_zero,zero_add] at he
    exact cross_state (by rw [he,LinearMap.zero_apply])
  have hb : b • cross state = 0 := by
    have he := LinearMap.congr_fun h state
    simpa only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
      angular_state,smul_zero,zero_add,sub_zero,LinearMap.zero_apply] using he
  have he := (smul_eq_zero.mp hb).resolve_right cross_state
  rw [he,zero_smul,add_zero] at h
  exact ⟨(smul_eq_zero.mp h).resolve_right (smul_ne_zero (inv_ne_zero hs.ne') hn),he⟩

end Rotation

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
