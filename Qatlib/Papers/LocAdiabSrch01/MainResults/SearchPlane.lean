/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocAdiabSrch01.MainResults.GapSchedule.Spectrum
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The marked and unmarked coordinates of the search Hamiltonian

Equations (7)–(11) of [RolandCerf2002] use all `N` basis labels, including
label zero. The first coordinate below is the marked state and the second
is the normalized sum over the other `N-1` labels. This identifies the
real matrix `GapSchedule.reducedHam` with an invariant plane of the
full complex Hamiltonian.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LocAdiabSrch01.MainResults.Search

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open GapSchedule
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

/-- Interpolation of the two rank-one penalties in Eqs. (8)–(11). -/
def hamiltonian (m : Fin N) (s : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((1-s:ℝ):ℂ) • (1 - outerProduct (Uniform (Fin N))) +
    (s:ℂ) • (1 - outerProduct (Ket m))

/-- The complex extension of the two-dimensional matrix in the gap calculation. -/
def block (N s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (reducedHam N s).map Complex.ofReal

/-- Injection of the marked and symmetric unmarked amplitudes. -/
def plane (m : Fin N) : QState (Fin 2) →ₗ[ℂ] QState (Fin N) where
  toFun v i := if i = m then v 0 else v 1 / (Real.sqrt ((N:ℝ)-1):ℂ)
  map_add' v w := by
    funext i
    by_cases hi : i = m <;> simp [hi, add_div]
  map_smul' a v := by
    funext i
    by_cases hi : i = m <;> simp [hi, mul_div_assoc]

/-- The initial state expressed in the two plane coordinates. -/
def start (N : ℝ) : QState (Fin 2) :=
  ![(Real.sqrt N:ℂ)⁻¹, (Real.sqrt (N-1):ℂ) / (Real.sqrt N:ℂ)]

/-- A marked readout is the first coordinate. -/
@[simp] theorem plane_marked (m : Fin N) (v : QState (Fin 2)) : plane m v m = v 0 := by
  simp [plane]

private theorem root_ne (hN : 1 < N) : (Real.sqrt ((N:ℝ)-1):ℂ) ≠ 0 := by
  have h : (1:ℝ) < N := by exact_mod_cast hN
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'

private theorem root_sq (hN : 1 < N) :
    (Real.sqrt ((N:ℝ)-1):ℂ)^2 = (N:ℂ) - 1 := by
  have h : (1:ℝ) < N := by exact_mod_cast hN
  exact_mod_cast Real.sq_sqrt (by linarith : (0:ℝ) ≤ N-1)

/-- Uniform preparation on the full register, independent of the marked label. -/
theorem plane_start (hN : 1 < N) (m : Fin N) : plane m (start N) = Uniform (Fin N) := by
  funext i
  by_cases hi : i = m
  · simp [hi, start, Uniform]
  · simp [plane, start, hi, Uniform]
    field_simp [root_ne hN]

/-- The map preserves complex overlaps, hence also norms and orthogonality. -/
theorem plane_inner (hN : 1 < N) (m : Fin N) (u v : QState (Fin 2)) :
    Qatlib.Foundations.PureStateMath.Inner (plane m u) (plane m v) =
      Qatlib.Foundations.PureStateMath.Inner u v := by
  rw [inner_apply, inner_apply, Fin.sum_univ_two, ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
    plane_marked, plane_marked]
  congr 1
  have he (i : Fin N) (hi : i ∈ Finset.univ.erase m) :
      (starRingEnd ℂ) (plane m u i) * plane m v i =
        (starRingEnd ℂ) (u 1) * v 1 / (Real.sqrt ((N:ℝ)-1):ℂ)^2 := by
    simp [plane, (Finset.mem_erase.mp hi).1, div_mul_div_comm, pow_two]
  rw [Finset.sum_congr rfl he, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN.le, Nat.cast_one,
    ← root_sq hN]
  field_simp [root_ne hN]

/-- The reduced initial state is normalized as an ordinary complex pair. -/
theorem start_normalized (hN : 1 < N) : Normalized (start N) := by
  let m : Fin N := ⟨0, by omega⟩
  rw [normalized_iff_inner_self, ← plane_inner hN m, plane_start hN]
  exact inner_self_eq_one (normalized_uniform (by simp; omega))

/-- The full Hamiltonian is Hermitian at every interpolation parameter. -/
theorem hermitian (m : Fin N) (s : ℝ) : (hamiltonian m s).IsHermitian := by
  have h : Normalized (Uniform (Fin N)) := normalized_uniform (by simp; exact Nat.zero_lt_of_lt m.isLt)
  have h₀ := (isOrthogonalProjector_outerProduct h).2
  have h₁ := (isOrthogonalProjector_outerProduct (normalized_ket m)).2
  exact ((isHermitian_one.sub h₀).smul (by simp [IsSelfAdjoint, RCLike.star_def])).add
    ((isHermitian_one.sub h₁).smul (by simp [IsSelfAdjoint, RCLike.star_def]))

/-- The reduced matrix remains Hermitian after extension of scalars. -/
theorem block_hermitian (N s : ℝ) : (block N s).IsHermitian := by
  rw [IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block, reducedHam]

/-- Coordinate action of Eq. (11). The coefficient of the marked
projector is negative in the Hamiltonian decomposition of Eqs. (21)–(23). -/
theorem action (m : Fin N) (s : ℝ) (v : QState (Fin N)) :
    hamiltonian m s *ᵥ v =
      v - ((1-(s:ℂ)) * Qatlib.Foundations.PureStateMath.Inner (Uniform (Fin N)) v) •
        Uniform (Fin N) - ((s:ℂ) * v m) • Ket m := by
  have he : Qatlib.Foundations.PureStateMath.Inner (Ket m) v = v m := by
    simp [inner_apply, Ket]
  rw [hamiltonian, add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, sub_mulVec,
    one_mulVec, outerProduct_mulVec, outerProduct_mulVec, he]
  funext i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

private theorem uniform_overlap (hN : 1 < N) (m : Fin N) (v : QState (Fin 2)) (i : Fin N) :
    Qatlib.Foundations.PureStateMath.Inner (Uniform (Fin N)) (plane m v) *
        Uniform (Fin N) i =
      (v 0 + (Real.sqrt ((N:ℝ)-1):ℂ) * v 1) / (N:ℂ) := by
  have h : (Real.sqrt (N:ℝ):ℂ) ^ 2 = (N:ℂ) :=
    by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
  conv_lhs =>
    lhs
    rw [← plane_start hN m, plane_inner hN, inner_apply, Fin.sum_univ_two]
  simp [start, Uniform]
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hN
  have hp : (Real.sqrt (N:ℝ):ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Nat.zero_lt_of_lt hN)).ne'
  field_simp
  rw [h]
  ring

/-- Restricting the full Hamiltonian to the marked and uniform-unmarked
coordinates recovers the matrix used in the source gap calculation. -/
theorem intertwines (hN : 1 < N) (m : Fin N) (s : ℝ) (v : QState (Fin 2)) :
    hamiltonian m s *ᵥ plane m v = plane m (block N s *ᵥ v) := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hN
  rw [action, plane_marked]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, uniform_overlap hN]
  by_cases hi : i = m
  · simp [hi, Ket, block, reducedHam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
    ring
  · simp [hi, plane, Ket, block, reducedHam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [root_ne hN]
    rw [← root_sq hN]
    ring

end Qatlib.Papers.LocAdiabSrch01.MainResults.Search
