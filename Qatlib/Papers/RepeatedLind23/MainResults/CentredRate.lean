/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CentredFit

@[expose] public section

/-!
# Worst-case convergence rate under centering alone

The bound covers both maps on a full ordered bath pass. Its dependence on
the number of repetitions agrees with the coherent-qubit obstruction.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Centred

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Papers.RepeatedLind23.MainResults.RIBudgets
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Thermal (Joint share peak le_peak coefficient)

variable {D m : ℕ}

/-- Uniform first-order estimate for a finite list of interactions. -/
def rate (hm : 0 < m) (H : Operator D) (J : Fin m → Joint D) :=
  peak hm fun i => 2 * ‖share m H‖ + 2 * ‖J i‖ ^ 2

/-- Uniform one-step remainder coefficient, including both mixed orders. -/
def residualRate (hm : 0 < m) (H : Operator D) (E : Fin m → Operator 2)
    (J : Fin m → Joint D) :=
  peak hm fun i => allowance (share m H) (E i) (J i)

/-- The actual Hamiltonians at the limiting scaling. -/
def baths (H : Operator D) (E : Fin m → Operator 2) (J : Fin m → Joint D)
    (t : ℝ) (n : ℕ) :=
  fun i => limiting (share m H) (E i) (J i) (t / n)

theorem rate_nonneg (hm : 0 < m) (H : Operator D) (J : Fin m → Joint D) :
    0 ≤ rate hm H J :=
  le_trans (by positivity) (le_peak hm
    (fun i => 2 * ‖share m H‖ + 2 * ‖J i‖ ^ 2) ⟨0,hm⟩)

theorem residual_nonneg (hm : 0 < m) (H : Operator D) (E : Fin m → Operator 2)
    (J : Fin m → Joint D) : 0 ≤ residualRate hm H E J :=
  le_trans (allowance_nonneg _ _ _) (le_peak hm
    (fun i => allowance (share m H) (E i) (J i)) ⟨0,hm⟩)

private theorem scale (m : ℕ) (G : GKSL D) {τ a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < τ) (hs : τ ≤ 1) :
    τ ^ 2 * lindbladOneNorm G ^ 2 / 2 + passCost m (τ*a) (τ*Real.sqrt τ*b) ≤
    τ * Real.sqrt τ * coefficient G m a b := by
  have hx := Real.sqrt_nonneg τ
  have hu := Real.sqrt_le_one.mpr hs
  have hτ : τ ≤ Real.sqrt τ := by nlinarith [Real.sq_sqrt ht.le]
  have hm : 0 ≤ (m : ℝ) * (m-1) := by
    cases m with
    | zero => simp
    | succ k => push_cast; nlinarith
  have h₁ := mul_le_mul_of_nonneg_left hτ (show 0 ≤ τ * lindbladOneNorm G ^ 2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hτ
    (show 0 ≤ τ * ((m : ℝ)*(m-1)) * a ^ 2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ τ * Real.sqrt τ * ((m : ℝ)*(m-1)) * a * b by positivity)
  unfold coefficient passCost
  linarith

/-- Corrected bound for the general centred setting of Theorem 2 and Corollary 2.2. -/
theorem comparison {G : GKSL D} {E B : Fin m → Operator 2} {J : Fin m → Joint D}
    (hm : 0 < m) (he : ∀ i, (E i).IsHermitian) (hj : ∀ i, (J i).IsHermitian)
    (hb : ∀ i, IsDensityOperator (B i)) (hc : ∀ i, CentredAt (J i) (B i))
    (hg : Matches G J B) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) (hs : t / n ≤ 1) :
    let a := rate hm G.ham J
    let b := residualRate hm G.ham E J
    let M := baths G.ham E J t n
    max (correspondenceError G M B t n) (secondError G M B t n) ≤
      Real.exp (t * Real.sqrt (t / n) * (m * b)) *
        (t * Real.sqrt (t / n) * coefficient G m a b) := by
  let a := rate hm G.ham J
  let b := residualRate hm G.ham E J
  let τ := t / n
  let M := baths G.ham E J t n
  let L (i : Fin m) (X : Operator D) := (τ : ℂ) • generator (share m G.ham) (J i) (B i) X
  have ha : 0 ≤ a := rate_nonneg _ _ _
  have hd : 0 ≤ b := residual_nonneg _ _ _ _
  have hτ : (n : ℝ) * τ = t := by unfold τ; field_simp
  have ht' : 0 < τ := by unfold τ; positivity
  have hsum (X : Operator D) : ∑ i, L i X = (τ : ℂ) • lindbladMap G X := by
    unfold L
    rw [← Finset.smul_sum, generator_sum hm hg]
  have hfit (i : Fin m) := fits (Thermal.share_hermitian G.hamHermitian m)
    (he i) (hj i) (hb i) (hc i) ht' hs
    (le_peak hm (fun j => 2 * ‖share m G.ham‖ + 2 * ‖J j‖ ^ 2) i)
    (le_peak hm (fun j => allowance (share m G.ham) (E j) (J j)) i)
  have hu (f : Fin m → Operator D → Operator D)
      (hf : ∀ i, Fits (f i) (L i) (τ*a) (τ*Real.sqrt τ*b) (τ*Real.sqrt τ*b)) :
      inducedOneNorm (fun X => lindbladSemigroup G t X - (run f)^[n] X) ≤
        Real.exp (t * Real.sqrt τ * (m * b)) * (t * Real.sqrt τ * coefficient G m a b) := by
    refine (repeated G f L n ht'.le hτ hf hsum).trans ?_
    have hx : (n : ℝ) * (m * (τ * Real.sqrt τ * b)) = t * Real.sqrt τ * (m * b) := by
      rw [← hτ]
      ring
    rw [hx, mul_comm (n : ℝ) (Real.exp _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_left (scale m G ha hd ht' hs) (Nat.cast_nonneg n)).trans ?_
    rw [← hτ]
    exact le_of_eq (by ring)
  exact max_le
    (hu (fun i => riStepFromHamiltonian (M i) (B i) τ) (fun i => hfit i _ (.inl rfl)))
    (hu (fun i => secondStep (M i) (B i) τ) (fun i => hfit i _ (.inr rfl)))

end Qatlib.Papers.RepeatedLind23.MainResults.Centred
