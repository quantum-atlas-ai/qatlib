/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.PolarCompletion
import Qatlib.Papers.QImagTime19.MainResults.NormWeight
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bounded Hamiltonians for the local QITE update

The finite-dimensional argument of a unitary is well defined even if
the spectrum contains `-1`. The resulting Hamiltonian gives the exact
exponential and the linear approximation discussed next to Eq. (35) of
arXiv:1901.07653v3. Its bound is uniform in the Trotter step count
with the local register and inverse temperature fixed.

The logarithm proof uses the functional calculus of Jireh Loreaux's
`Mathlib.Analysis.CStarAlgebra.Unitary.Connected`. Finiteness of the
spectrum supplies continuity on the spectrum without a branch-cut
assumption.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open scoped ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D]

private theorem exp_angle (U : Matrix.unitaryGroup D ℂ) :
    selfAdjoint.expUnitary (Unitary.argSelfAdjoint U) = U := by
  have hc := U.val.finite_spectrum.continuousOn (fun z : ℂ => (z.arg : ℂ))
  apply Subtype.ext
  rw [selfAdjoint.expUnitary_coe, Unitary.argSelfAdjoint_coe,
    ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul .., ← cfc_comp' (hf := hc)]
  refine Eq.trans (cfc_congr ?_) (cfc_id' ℂ U.val)
  intro z hz
  have hu := spectrum.norm_eq_one_of_unitary U.property hz
  simpa only [hu, Complex.ofReal_one, one_mul, Complex.exp_eq_exp_ℂ, mul_comm _ Complex.I,
    smul_eq_mul] using Complex.norm_mul_exp_arg_mul_I z

private theorem angle_bound (U : Matrix.unitaryGroup D ℂ) :
    ‖Unitary.argSelfAdjoint U‖ ≤ Real.pi / 2 * ‖U.val - 1‖ := by
  let a := ‖Unitary.argSelfAdjoint U‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : a ≤ Real.pi := Unitary.norm_argSelfAdjoint_le_pi U
  have he : ‖U.val - 1‖ ^ 2 = 2 * (1 - Real.cos a) := by
    simpa only [exp_angle U] using selfAdjoint.norm_sq_expUnitary_sub_one hb
  have hs : Real.sin (a / 2) ^ 2 = 1/2 - Real.cos a / 2 := by
    rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hn := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ a / 2) (by linarith)
  have hd : ‖U.val - 1‖ = 2 * Real.sin (a / 2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [he, mul_pow, hs]
    ring
  have hm := Real.mul_le_sin (by positivity : 0 ≤ a / 2) (by linarith)
  rw [hd]
  calc
    a = Real.pi / 2 * (2 * (2 / Real.pi * (a / 2))) := by
      field_simp
    _ ≤ _ := by gcongr

/-- A completion fixed by the near-identity existence proof on physical
inputs. For matrices outside its hypotheses use the original SVD gate. -/
def completion (H : Matrix D D ℂ) (τ : ℝ) (ρ : Matrix D D ℂ) [Nonempty D] :
    Matrix.unitaryGroup D ℂ := by
  classical
  exact if h : ‖H‖ ≤ 1 ∧ ρ.PosSemidef then (exists_near h.1 τ h.2).choose else gate H τ ρ

variable [Nonempty D]

/-- A local Hermitian generator selected using only the input marginal,
local Hamiltonian, inverse temperature and number of Trotter cycles.
The exact rule uses classical choice on the domain register. -/
def generator (H : Matrix D D ℂ) (β : ℝ) (n : ℕ) (ρ : Matrix D D ℂ) : Matrix D D ℂ :=
  (n : ℝ) • (Unitary.argSelfAdjoint (completion H (β / n) ρ)).val

/-- The actual local pulse `exp(iA/n)`. -/
def pulse (n : ℕ) (A : Matrix D D ℂ) : Matrix D D ℂ :=
  NormedSpace.exp ((Complex.I / n) • A)

private theorem pulse_eq (H : Matrix D D ℂ) (β : ℝ) {n : ℕ} (hn : 0 < n)
    (ρ : Matrix D D ℂ) :
    pulse n (generator H β n ρ) = (completion H (β / n) ρ).val := by
  let U := completion H (β / n) ρ
  have h := congrArg Subtype.val (exp_angle U)
  rw [selfAdjoint.expUnitary_coe] at h
  rw [pulse, generator, ← Complex.coe_smul, Complex.ofReal_natCast, smul_smul,
    div_mul_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)]
  exact h

/-- The generator yields a genuine unitary and the gate's full action
on the local matrix. No lower bound on its singular values is required. -/
theorem generator_action (H : Matrix D D ℂ) (β : ℝ) {n : ℕ} (hn : 0 < n)
    (ρ : Matrix D D ℂ) :
    let U := pulse n (generator H β n ρ)
    U ∈ Matrix.unitaryGroup D ℂ ∧ U * ρ = (gate H (β/n) ρ).val * ρ := by
  dsimp only
  rw [pulse_eq H β hn ρ]
  refine ⟨(completion H _ ρ).property, ?_⟩
  rw [completion]
  split
  · next h => exact (exists_near h.1 (β/n) h.2).choose_spec.1
  · rfl

private theorem estimate_generator {H ρ : Matrix D D ℂ} {β : ℝ} {n : ℕ}
    (hH : ‖H‖ ≤ 1) (hρ : ρ.PosSemidef) (hβ : 0 ≤ β) (hn : 0 < n) (ht : 2 * β ≤ n) :
    ‖generator H β n ρ‖ ≤ Real.pi * Real.sqrt (2 * Fintype.card D) * β := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hτ : β / n ≤ 1 / 2 := by rw [div_le_iff₀ hn']; linarith
  have hexp : Real.exp (β / n) ≤ 2 := by
    refine (Real.exp_le_exp.mpr hτ).trans ?_
    have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    norm_num at h
    exact h
  let U := completion H (β / n) ρ
  have hd : ‖U.val - 1‖ ≤ Real.sqrt (2 * Fintype.card D) * (2 * (β / n)) := by
    have h := (exists_near hH (β/n) hρ).choose_spec.2
    dsimp only [U]
    rw [completion, dite_eq_left (And.intro hH hρ)]
    apply h.trans
    rw [abs_of_nonneg (by positivity : 0 ≤ β / n)]
    gcongr
  rw [generator, norm_smul, Real.norm_of_nonneg hn'.le]
  have ha := angle_bound U
  calc
    _ ≤ (n:ℝ) * (Real.pi / 2 * (Real.sqrt (2 * Fintype.card D) * (2 * (β / n)))) :=
      mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hd (by positivity))) hn'.le
    _ = Real.pi * Real.sqrt (2 * Fintype.card D) * β := by field_simp

omit [Nonempty D] in
private theorem pulse_linear {A : Matrix D D ℂ} {K : ℝ} (hA : ‖A‖ ≤ K) (n : ℕ) :
    ‖pulse n A - (1 + (Complex.I / n) • A)‖ ≤
      Real.exp (K / n) * (K / n)^2 / 2 := by
  have h := NormWeight.exponential_tail (Complex.I • A) (1/(n:ℝ))
  have he : (1/(n:ℝ)) • (Complex.I • A) = (Complex.I / n) • A := by
    rw [← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
      smul_smul, one_div, mul_comm, ← div_eq_mul_inv]
  rw [he, norm_smul, Complex.norm_I, one_mul, abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)),
    one_div, inv_mul_eq_div] at h
  have hk : 0 ≤ K := (norm_nonneg _).trans hA
  exact h.trans (by gcongr)

/-- Eq. (35) on a fixed register. The bound `K` is independent of `n`
and the density spectrum. It depends on the domain dimension and `β`.
The selected Hamiltonian itself may depend on `n`. -/
theorem bounded_generator {H ρ : Matrix D D ℂ} {β : ℝ} {n : ℕ}
    (hH : ‖H‖ ≤ 1) (hρ : ρ.PosSemidef) (hβ : 0 ≤ β) (hn : 0 < n) (ht : 2 * β ≤ n) :
    let A := generator H β n ρ
    let K := Real.pi * Real.sqrt (2 * Fintype.card D) * β
    A.IsHermitian ∧ ‖A‖ ≤ K ∧ pulse n A ∈ Matrix.unitaryGroup D ℂ ∧
      pulse n A * ρ = (gate H (β/n) ρ).val * ρ ∧
      ‖pulse n A - (1 + (Complex.I / n) • A)‖ ≤
        Real.exp (K / n) * (K / n)^2 / 2 := by
  intro A K
  have ha := estimate_generator hH hρ hβ hn ht
  have hu := generator_action H β hn ρ
  refine ⟨?_, ha, hu.1, hu.2, pulse_linear ha n⟩
  exact (Matrix.isHermitian_iff_isSelfAdjoint.mpr
    (Unitary.argSelfAdjoint (completion H (β / n) ρ)).property).smul
      (k := (n:ℝ)) (by simp [IsSelfAdjoint])

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
