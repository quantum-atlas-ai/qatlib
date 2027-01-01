/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ThermalFit

@[expose] public section

/-!
# Full induced-norm comparison for arbitrary coupling

Eq. (15) identifies the generator, with the system Hamiltonian distributed
across the pass. The estimates include the mismatch in Appendix A, the
ordered-pair correction and the possible growth of the truncation.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Thermal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder

variable {D m : ℕ}

/-- The system contribution of a single collision in Eq. (17). -/
def share (m : ℕ) (H : Operator D) := (m : ℂ)⁻¹ • H

theorem share_hermitian {H : Operator D} (hH : H.IsHermitian) (m : ℕ) :
    (share m H).IsHermitian := by
  unfold share Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hH.eq]
  simp

theorem share_norm (m : ℕ) (H : Operator D) : ‖share m H‖ = ‖H‖ / m := by
  rw [share, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]

/-- Eq. (15) on all input operators. The two thermal jumps are obtained by
evaluating the double commutator in `noise`. -/
def Matches (G : GKSL D) (V : Fin m → Operator D) (p : Fin m → ℝ) : Prop :=
  ∀ X, lindbladMap G X = drift G.ham X + ∑ i, noise (V i) (p i) X

theorem generator_sum {G : GKSL D} {V : Fin m → Operator D} {p : Fin m → ℝ}
    (hm : 0 < m) (h : Matches G V p) (X : Operator D) :
    (∑ i, generator (share m G.ham) (V i) (p i) X) = lindbladMap G X := by
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : drift (share m G.ham) X = (m : ℂ)⁻¹ • drift G.ham X := by
    simp only [share, drift, RIBudgets.commutator, Matrix.smul_mul, Matrix.mul_smul,
      smul_sub, smul_smul, mul_comm]
  simp only [generator, he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, h X]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- Hamiltonians of the ordered pass for arbitrary real couplings. -/
def joints (H : Operator D) (V : Fin m → Operator D) (ω g : Fin m → ℝ) : Fin m → Joint D :=
  fun i => joint (share m H) (V i) (ω i) (g i)

/-- Nonasymptotic bounds for Eqs. (16), (28) and the general-coupling
comparison in Appendix A. `A`, `B` and `R` bound explicit one-bath functions. -/
theorem comparison {G : GKSL D} {V : Fin m → Operator D} {p : Fin m → ℝ}
    (hm : 0 < m) (h : Matches G V p) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ω g : Fin m → ℝ) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {A B R : ℝ} (ha : ∀ i, rate (share m G.ham) (V i) ≤ A)
    (hb : ∀ i, bias (share m G.ham) (V i) (g i) (t / n) ≤ B)
    (hr : ∀ i, tail (share m G.ham) (V i) (ω i) (g i) (t / n) ≤ R) :
    correspondenceError G (joints G.ham V ω g) (fun i => state (p i)) t n ≤
      n * ((t / n) ^ 2 * lindbladOneNorm G ^ 2 / 2 +
        passCost m (t / n * A) (B+R)) ∧
    secondError G (joints G.ham V ω g) (fun i => state (p i)) t n ≤
      n * Real.exp (n * (m * R)) * ((t / n) ^ 2 * lindbladOneNorm G ^ 2 / 2 +
        passCost m (t / n * A) B) := by
  let τ := t / n
  let L (i : Fin m) (X : Operator D) := (τ : ℂ) • generator (share m G.ham) (V i) (p i) X
  have hτ : n * τ = t := by unfold τ; field_simp
  have hτ' : 0 ≤ τ := by unfold τ; positivity
  have hs (X : Operator D) : ∑ i, L i X = (τ : ℂ) • lindbladMap G X := by
    unfold L
    rw [← Finset.smul_sum, generator_sum hm h]
  have hf (i : Fin m) := fit_both (share_hermitian G.hamHermitian m) (V i)
    (ω i) (p i) (g i) (state_density (hp i).1 (hp i).2) hτ' (ha i) (hb i) (hr i)
  constructor
  · have he := repeated G _ L n hτ' hτ (fun i => (hf i).1) hs
    rw [mul_zero, mul_zero, Real.exp_zero, mul_one] at he
    exact he
  · exact repeated G _ L n hτ' hτ (fun i => (hf i).2) hs

end Qatlib.Papers.RepeatedLind23.MainResults.Thermal
