/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Necessary number of segments for the eigenphase requirement

Product-formula estimates for the spectral setting of [ProdFormSpec21],
arXiv:2102.12655v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Implementation

open Qatlib.Papers.ProdFormSpec21.MainResults
open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.QubitPauli
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder InnerProductSpace Classical
variable {D N n m k L : ℕ} {s t x y h δ ε gap E : ℝ}
variable {F G A B : Matrix (Fin D) (Fin D) ℂ}
variable {i l : Fin D}
variable {e : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v : EuclideanSpace ℂ (Fin D)} {u : Fin D → ℝ}
variable {σ : Fin D ≃ (Fin (n+1) → Bool)} {j : Fin (n+1)}


namespace EchoFamily

variable {a r : ℕ}
variable {ρ : Fin D ≃ (Fin (size a + 1) → Bool)} {p q : Fin D}
open PhaseCircuit
open Filter
variable {C c : ℝ}


/-- A unit-time simulation satisfying the phase tolerance requires quintic growth in
the bank width. Even the phase-error prefactor may be chosen arbitrarily. -/
theorem necessary (ρ : Fin D ≃ (Fin (size a + 1) → Bool)) (ha : 3 ≤ a) (hL : 0 < L)
    (hr : (a:ℝ)^3*(1/L) ≤ 1)
    (hf : Effective (productStep (1/L) (labelledLayers (term ρ) (groups a))) F (1/L))
    (he : Energies F e u) (j : Fin D) (h : |u j-level ρ (top ρ)| ≤ C*resolution a) :
    (a:ℝ)^5 ≤ Real.sqrt (128*C)*L := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hl := (drift ρ ha (by positivity) hr hf he j).trans h
  rw [resolution] at hl
  field_simp at hl
  rw [← div_le_iff₀ (by positivity : 0 < (L:ℝ))]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,div_le_iff₀ (by positivity)]
  linarith only [hl]

/-- The rounded expression in (39) grows only quartically. -/
theorem upper (ha : 0 < a) (hC : 0 ≤ C) :
    C*stepsScale (count a) 1 (resolution a) (spacing (size a))+1 ≤
      (196*C+1)*(a:ℝ)^4 := by
  rw [segments_eq ha]
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) (count_bounds ha).2.1 2
  have hp : (1:ℝ) ≤ a := by exact_mod_cast ha
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ (a:ℝ)^2*C by positivity),
    one_le_pow₀ hp (n:=4)]

/-- There is room for any fixed multiple of the square root of the register size
before reaching the linear scale in the bank width. -/
theorem root_small (C : ℝ) :
    ∀ᶠ a : ℕ in atTop, C*Real.sqrt (count a) < (a:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (7*C^2)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1] with a hx ha
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hh := mul_lt_mul_of_pos_right (hn.trans_le (Nat.cast_le.mpr hx))
    (by positivity : 0 < (a:ℝ))
  linarith only [hh,mul_le_mul_of_nonneg_left (count_bounds ha).2.1 (sq_nonneg C)]

/-- Any count meeting the lower bound beats the rounded scale (39) even after
multiplication by twice the square root of system size. -/
theorem overshoot {K : ℝ} (hk : 0 ≤ K) (hC : 0 ≤ C) :
    ∀ᶠ a : ℕ in atTop, ∀ L : ℕ, (a:ℝ)^5 ≤ K*L →
      2*Real.sqrt (count a)*(C*stepsScale (count a) 1 (resolution a) (spacing (size a))+1) < L := by
  filter_upwards [root_small (2*K*(196*C+1)),eventually_ge_atTop 1] with a hx ha
  intro L hL
  have ht := mul_lt_mul_of_pos_right hx (show 0 < (a:ℝ)^4 by positivity)
  have hu := mul_le_mul_of_nonneg_left (upper ha hC)
    (show 0 ≤ 2*K*Real.sqrt (count a) by positivity)
  apply lt_of_mul_lt_mul_left _ hk
  linarith only [ht,hu,hL]

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
