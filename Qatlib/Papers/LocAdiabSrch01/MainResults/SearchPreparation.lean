/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.SearchTrajectory
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform preparation and the lower summation index in Eq. (7)

The text of [RolandCerf2002] indexes the database from `0` to `N-1`,
but the display in Eq. (7) starts the sum at `1`. With the printed
normalizing constant this omits probability `1/N`. In particular, the
literal initial penalty has no zero eigenvector other than the zero
vector. The uniform state on all labels gives the stated ground space.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AdiabaticFail05.MainResults
open GapSchedule
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Papers.AdiabLimit07.MainResults

variable [NeZero N]

/-- Eq. (7) read with the printed starting index and the full-size
normalizing factor. -/
def omittedZero (N : ℕ) [NeZero N] : QState (Fin N) :=
  (Real.sqrt N:ℂ)⁻¹ • ∑ i ∈ Finset.univ.erase (0:Fin N), Ket i

/-- Squared norm of the displayed expression, including the empty sum
for a one-item database. -/
theorem omitted_mass (N : ℕ) [NeZero N] :
    nrmSq (omittedZero N) = ((N:ℝ)-1)/N ∧ ¬ Normalized (omittedZero N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have he (i : Fin N) : omittedZero N i = if i = 0 then 0 else (Real.sqrt N:ℂ)⁻¹ := by
    by_cases hi : i = 0 <;>
      simp [omittedZero, Finset.sum_apply, Qatlib.Foundations.PureStateMath.Ket, hi]
  have hs : nrmSq (omittedZero N) = ((N:ℝ)-1)/N := by
    rw [nrmSq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0:Fin N)), he, ite_eq_left rfl,
      norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
    have hi (i : Fin N) (h : i ∈ Finset.univ.erase 0) : ‖omittedZero N i‖^2 = 1/(N:ℝ) := by
      rw [he, ite_eq_right (Finset.mem_erase.mp h).1, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        inv_pow, sq_abs, Real.sq_sqrt hn.le, one_div]
    rw [Finset.sum_congr rfl hi, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.pos N), Nat.cast_one,
      mul_one_div]
  refine ⟨hs, fun h => ?_⟩
  have hh : ((N:ℝ)-1)/N = 1 := hs.symm.trans h
  linarith only [(div_lt_one hn).mpr (by linarith : (N:ℝ)-1 < N), hh]

/-- If Eq. (7) is used literally in Eq. (8), the resulting matrix has
trivial kernel. -/
theorem omitted_kernel (w : QState (Fin N)) :
    (1 - outerProduct (omittedZero N)) *ᵥ w = 0 ↔ w = 0 := by
  rw [sub_mulVec, one_mulVec, outerProduct_mulVec, sub_eq_zero]
  refine ⟨fun h => ?_, ?_⟩
  · let c := QInner (omittedZero N) w
    have he : c = c * QInner (omittedZero N) (omittedZero N) := by
      exact (congrArg (QInner (omittedZero N)) h).trans
        (AdiabLimit07.MainResults.inner_smul_right _ _ _)
    have hc : c = 0 := by
      by_contra hn
      have ht := mul_left_cancel₀ hn ((mul_one c).trans he)
      exact (omitted_mass N).2 ((normalized_iff_inner_self _).mpr ht.symm)
    change w = c • omittedZero N at h
    rwa [hc, zero_smul] at h
  · rintro rfl
    simp [Qatlib.Foundations.PureStateMath.Inner]

omit [NeZero N] in
private theorem penalty_kernel {u : QState (Fin N)} (hu : Normalized u)
    (w : QState (Fin N)) :
    (1 - outerProduct u) *ᵥ w = 0 ↔ ∃ c : ℂ, w = c • u := by
  rw [sub_mulVec, one_mulVec, outerProduct_mulVec, sub_eq_zero]
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨c, rfl⟩
  rw [show Qatlib.Foundations.PureStateMath.Inner u (c • u) = c * QInner u u from
    AdiabLimit07.MainResults.inner_smul_right _ _ _, show QInner u u = 1 from inner_self_eq_one hu,
    mul_one]

omit [NeZero N] in
/-- With the full uniform superposition, the endpoint kernels are precisely
the spans of that state and of the marked basis state, respectively. -/
theorem endpoint_kernels (m : Fin N) (w : QState (Fin N)) :
    (hamiltonian m 0 *ᵥ w = 0 ↔ ∃ c : ℂ, w = c • Uniform (Fin N)) ∧
    (hamiltonian m 1 *ᵥ w = 0 ↔ ∃ c : ℂ, w = c • Ket m) := by
  simpa [hamiltonian] using And.intro
    (penalty_kernel (normalized_uniform (I := Fin N) (by simp; exact Nat.zero_lt_of_lt m.isLt)) w)
    (penalty_kernel (normalized_ket m) w)

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search
