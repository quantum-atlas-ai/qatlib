/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Rotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact phase extraction by real arithmetic and square roots

To synthesize controlled gates for Eq. (36) of arXiv:1901.07653v3
we will need a square root of a two-by-two unitary. Its determinant
phase can be recovered using a real square root and two real divisions.
At the exceptional point `−1` we return `i` directly.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open DenseElimination

namespace Qubit

variable {U V : Matrix Bool Bool ℂ}

/-- Real arithmetic for a square root of a unit scalar. Compute the
shift and test zero. In the second branch also double the shift, take
its square root, and divide both real coordinates. -/
def phaseRoot (z : ℂ) : Run ℂ :=
  let t := 1 + z.re
  if t = 0 then ⟨Complex.I, 2⟩ else
    let r := Real.sqrt (2*t)
    ⟨⟨t/r, z.im/r⟩, 6⟩

theorem phaseRoot_work (z : ℂ) : (phaseRoot z).work ≤ 6 := by
  dsimp only [phaseRoot]
  split <;> norm_num

theorem phaseRoot_neg_one : phaseRoot (-1) = ⟨Complex.I,2⟩ := by
  simp [phaseRoot]

private theorem unit_norm {z : ℂ} (h : star z * z = 1) : ‖z‖ = 1 := by
  have hs : Complex.normSq z = 1 := by
    have he := Complex.normSq_eq_conj_mul_self (z := z)
    rw [show (starRingEnd ℂ) z * z = 1 from h] at he
    exact Complex.ofReal_inj.mp he
  rw [Complex.norm_def, hs, Real.sqrt_one]

private theorem root_square {z : ℂ} (hz : star z * z = 1) : (phaseRoot z).value ^ 2 = z := by
  have hr : z.re*z.re + z.im*z.im = 1 := by
    simpa [Complex.mul_re] using congrArg Complex.re hz
  by_cases ht : 1 + z.re = 0
  · have hx : z.re = -1 := by linarith
    have hy : z.im = 0 := by rw [hx] at hr; nlinarith
    have h : z = -1 := Complex.ext (by simp [hx]) (by simp [hy])
    rw [h, phaseRoot_neg_one]
    exact Complex.I_sq
  let r := Real.sqrt (2 * (1 + z.re))
  have ht' : 0 < 1 + z.re := lt_of_le_of_ne (by nlinarith [sq_nonneg z.im]) (Ne.symm ht)
  have hp : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have he : (phaseRoot z).value = (1+z)/(r:ℂ) := by
    dsimp only [phaseRoot]
    rw [ite_eq_right ht]
    change (⟨(1 + z.re) / r,z.im / r⟩ : ℂ) = (1+z)/(r:ℂ)
    apply Complex.ext <;> simp
  have hs : (r : ℂ)^2 = 2 + (z + star z) := by
    have h : r^2 = 2 * (1 + z.re) := Real.sq_sqrt (by positivity)
    rw [← Complex.ofReal_pow, h]
    apply Complex.ext <;> simp
    ring
  rw [he, div_pow, div_eq_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne')), hs]
  linear_combination -hz

/-- The selected root has unit norm for every point on the circle. -/
theorem phaseRoot_spec {z : ℂ} (hz : star z * z = 1) :
    ‖(phaseRoot z).value‖ = 1 ∧ (phaseRoot z).value^2 = z := by
  have h := congrArg norm (root_square hz)
  rw [norm_pow, unit_norm hz] at h
  exact ⟨by nlinarith [norm_nonneg (phaseRoot z).value], root_square hz⟩

/-- Evaluate a two-by-two determinant by two complex products and
one subtraction. -/
def determinant (U : Matrix Bool Bool ℂ) : Run ℂ :=
  ⟨U false false * U true true - U false true * U true false, 6+6+2⟩

/-- Extract a scalar phase and a determinant-one unitary. Conjugating
the phase costs one sign change. Four complex products scale the
matrix entries. -/
def splitPhase (U : Matrix Bool Bool ℂ) : Run (ℂ × Matrix Bool Bool ℂ) :=
  (determinant U).bind fun z => (phaseRoot z).bind fun w => ⟨(w, star w • U), 1+4*6⟩

theorem splitPhase_work (U : Matrix Bool Bool ℂ) : (splitPhase U).work ≤ 45 := by
  dsimp only [splitPhase, Run.bind, determinant]
  have h := phaseRoot_work (U false false * U true true - U false true * U true false)
  omega

/-- All phase and special-unitary identities needed downstream, with
the global phase included in the last equality. -/
theorem splitPhase_spec (hU : U ∈ unitaryGroup Bool ℂ) :
    let w := (splitPhase U).value.1
    let W := (splitPhase U).value.2
    ‖w‖ = 1 ∧ W ∈ unitaryGroup Bool ℂ ∧ W.det = 1 ∧ w • W = U := by
  let w := (phaseRoot U.det).value
  have hd : star U.det * U.det = 1 := Unitary.star_mul_self_of_mem (Matrix.det_of_mem_unitary hU)
  have hw : ‖w‖ = 1 := (phaseRoot_spec hd).1
  have hs : w^2 = U.det := (phaseRoot_spec hd).2
  have hc : star w * w = 1 := by
    change (starRingEnd ℂ) w * w = 1
    rw [Complex.conj_mul', hw]
    norm_num
  have he : (splitPhase U).value = (w, star w • U) := by
    dsimp only [splitPhase, determinant, Run.bind, w]
    rw [det_apply_bool]
  rw [he]
  refine ⟨hw, smul_mem_unitaryGroup (by simpa only [norm_star] using hw) hU, ?_, ?_⟩
  · change (star w • U).det = 1
    rw [Matrix.det_smul, Fintype.card_bool, ← hs, ← mul_pow, hc, one_pow]
  · change w • star w • U = U
    rw [smul_smul, mul_comm, hc, one_smul]

end Qubit

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
