/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterTaylor.Tables
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.FilterStability
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized readout for a supplied sequence of numerical filter matrices
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.PolynomialPath

open Matrix Finset LocalSupport LocalFilter FilterScale
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (endpoint endpoint_succ endpoint_zero pairSum pairSum_eq)

variable {I : Type} [Fintype I] [DecidableEq I]
    {U : ℕ → Matrix I I ℂ} {ψ : State I} {L : ℕ}

/-- A numerical step has a nonzero output for each unit input.
This will follow from a certified polynomial remainder. -/
def Regular (U : ℕ → Matrix I I ℂ) : Prop := ∀ t x, ‖x‖ = 1 → act (U t) x ≠ 0

/-- The normalized path associated with arbitrary numerical matrices. -/
def path (U : ℕ → Matrix I I ℂ) (ψ : State I) : ℕ → State I
  | 0 => ψ
  | l+1 => normalize (act (U l) (path U ψ l))

omit [DecidableEq I] in
theorem unit (hu : Regular U) (hψ : ‖ψ‖ = 1) (L : ℕ) : ‖path U ψ L‖ = 1 := by
  induction L with
  | zero => exact hψ
  | succ l ih => exact norm_normalize_eq_one (hu l _ ih)

/-- Only endpoint amplitudes are needed for a normalization-free readout.
The unknown common scale cancels in every subsequent test. -/
theorem amplitude (hu : Regular U) (hψ : ‖ψ‖ = 1) (L : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i, endpoint U (amp ψ) L i = c * amp (path U ψ L) i := by
  induction L with
  | zero => exact ⟨1,one_ne_zero,fun i => by rw [endpoint_zero,path,one_mul]⟩
  | succ l ih =>
    obtain ⟨c,hc,he⟩ := ih
    let v := act (U l) (path U ψ l)
    have hn : (‖v‖:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hu l _ (unit hu hψ l)))
    refine ⟨c * (‖v‖ : ℂ), mul_ne_zero hc hn, fun i => ?_⟩
    rw [endpoint_succ,path]
    have hh : amp (normalize v) i = (‖v‖:ℂ)⁻¹ * amp v i := rfl
    change _ = c * (‖v‖:ℂ) * amp (normalize v) i
    rw [hh,←mul_assoc,mul_assoc c,mul_inv_cancel₀ hn,mul_one]
    change _ = c * ∑ j, U l i j * amp (path U ψ l) j
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [he]; ring

/-- Every quadratic form is divided by the genuine nonzero norm. -/
theorem readout (hu : Regular U) (hψ : ‖ψ‖ = 1) (L : ℕ) (M : Matrix I I ℂ) :
    pairSum U (amp ψ) L 1 ≠ 0 ∧ pairSum U (amp ψ) L M / pairSum U (amp ψ) L 1 =
      inner ℂ (path U ψ L) (act M (path U ψ L)) := by
  obtain ⟨c,hc,he⟩ := amplitude hu hψ L
  let x := path U ψ L
  have ha (B : Matrix I I ℂ) :
      pairSum U (amp ψ) L B = conj c*c * inner ℂ x (act B x) := by
    rw [pairSum_eq,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    change _ = conj c*c * ∑ i, (∑ j, B i j * amp x j) * conj (amp x i)
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,sum_mul,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [he,map_mul,x]
    ring
  have hx : ‖x‖ = 1 := unit hu hψ L
  have hz : conj c*c ≠ 0 := mul_ne_zero (by simpa using hc) hc
  rw [ha 1,act_one,inner_self_eq_norm_sq_to_K,hx,ha M]
  simpa using And.intro hz (mul_div_cancel_left₀ (inner ℂ x (act M x)) hz)

end Qatlib.Papers.QImagTime19.MainResults.PolynomialPath
