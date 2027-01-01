/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Implementation.EchoDrift
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Star.Instance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Comparison with the quadratic energy scale of equation (19)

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


/-- Number of physical qubits including the central one. -/
abbrev count (a : ℕ) := size a + 1

/-- From six groups of leaves to the total number of qubits. -/
theorem count_bounds (ha : 0 < a) :
    (a:ℝ) ≤ count a ∧ (count a:ℝ) ≤ 7*a ∧ 1 ≤ (count a:ℝ) := by
  unfold count size
  exact_mod_cast (show a ≤ 3*a+3*a+1 ∧ 3*a+3*a+1 ≤ 7*a ∧ 1 ≤ 3*a+3*a+1 by omega)

/-- Evaluate the gap normalization on this register. -/
theorem gap_eq (a : ℕ) : spacing (size a) = 1/(4*(count a:ℝ)) := by
  simp [spacing,count]

/-- The inverse gap is the active branch of the maximum. -/
theorem inverse_gap (a : ℕ) : 1 / spacing (size a) = 4*(count a:ℝ) := by
  rw [gap_eq,one_div_one_div]

/-- The coefficient in equation (19), after extracting the square of the time step. -/
theorem energy_scale (ha : 0 < a) :
    (count a:ℝ)^2 * max 1 (1/(spacing (size a))^2) = 16*(count a:ℝ)^4 := by
  have hh : 1 ≤ 4*(count a:ℝ) := by linarith [(count_bounds ha).2.2]
  rw [← _root_.one_div_pow,inverse_gap,max_eq_right (one_le_pow₀ hh)]
  ring

/-- The true coefficient exceeds every fixed multiple of the proposed one. -/
theorem exceeds (hC : 0 ≤ C) :
    ∀ᶠ a : ℕ in atTop,
      C * 16 * (count a:ℝ)^4 < (a:ℝ)^6 / 128 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (128*C*16*7^4)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1] with a hx ha
  have hp : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hu := (hn.trans_le (Nat.cast_le.mpr hx)).trans_le (le_self_pow₀ hp (by decide : 2 ≠ 0))
  have hd := pow_le_pow_left₀ (Nat.cast_nonneg _) (count_bounds ha).2.1 4
  have ht := mul_lt_mul_of_pos_right hu (show 0 < (a:ℝ)^4 by positivity)
  linarith only [ht,mul_le_mul_of_nonneg_left hd hC]

/-- An explicit admissible time interval inside any requested positive multiple of gap/N. -/
theorem interval (ha : 0 < a) (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ η ≤ c*spacing (size a)/count a ∧
      ∀ δ : ℝ, δ ≤ η → (a:ℝ)^3*δ ≤ 1 := by
  have hg := spacing_pos (size a)
  have hn : 0 < (count a:ℝ) := zero_lt_one.trans_le (count_bounds ha).2.2
  refine ⟨min (c*spacing (size a)/count a) (1/(a:ℝ)^3),by positivity,min_le_left _ _,?_⟩
  intro δ h
  exact (le_div_iff₀' (by positivity : 0 < (a:ℝ)^3)).mp (h.trans (min_le_right _ _))

end EchoFamily

end Qatlib.Papers.ProdFormSpec21.MainResults.Implementation
