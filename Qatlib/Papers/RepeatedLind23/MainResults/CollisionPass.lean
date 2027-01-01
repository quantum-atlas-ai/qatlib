/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionCompose

@[expose] public section

/-!
# Finite passes and iteration against the exact semigroup

Use the same fold order as `riPass`. At each repetition only the exact
Lindblad trajectory is used to propagate an existing error.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Collision

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder

variable {D m : ℕ}

/-- Ordered evaluation of a finite sequence of maps. -/
def run (f : Fin m → Operator D → Operator D) (X : Operator D) : Operator D :=
  (List.ofFn f).foldl (fun Y g => g Y) X

theorem pass_fits (f L : Fin m → Operator D → Operator D) {a b r : ℝ}
    (h : ∀ i, Fits (f i) (L i) a b r) :
    Fits (run f) (fun X => ∑ i, L i X) (m * a) (passCost m a b) (m * r) := by
  induction m with
  | zero => simp [Fits, run, passCost]
  | succ k ih =>
    have hk := ih (fun i => f i.succ) (fun i => L i.succ) (fun i => h i.succ)
    have he : run f = run (fun i : Fin k => f i.succ) ∘ f 0 := by
      funext X
      simp [run, List.ofFn_succ]
    have hsum (X : Operator D) : (∑ i, L i X) = L 0 X + ∑ i : Fin k, L i.succ X :=
      Fin.sum_univ_succ _
    simp only [he, hsum, passCost_succ, Nat.cast_succ, add_mul, one_mul]
    rw [add_comm (_ * a) a, add_comm (_ * r) r]
    exact compose (h 0) hk

theorem fit_distance {f : Operator D → Operator D} (G : GKSL D)
    {a b r τ : ℝ} (ht : 0 ≤ τ)
    (hf : Fits f (fun X => (τ : ℂ) • lindbladMap G X) a b r) (X : Operator D) :
    (lindbladSemigroup G τ X - f X).traceNorm ≤
      Real.exp r * (τ ^ 2 * lindbladOneNorm G ^ 2 / 2 + b) * X.traceNorm := by
  obtain ⟨_,_,hr,_,_,_,he⟩ := hf
  let Y := X + (τ : ℂ) • lindbladMap G X
  rw [show lindbladSemigroup G τ X - f X =
      (lindbladSemigroup G τ X - Y) - (f X - Y) by abel]
  refine (triangle _ _).trans ((add_le_add (flow_remainder G X ht) (he X)).trans ?_)
  have hx := Matrix.traceNorm_nonneg X
  have h := mul_le_mul_of_nonneg_right (Real.one_le_exp hr)
    (show 0 ≤ τ ^ 2 * lindbladOneNorm G ^ 2 / 2 * X.traceNorm by positivity)
  linarith

theorem iterate_distance (G : GKSL D) {f : Operator D → Operator D} {τ r c : ℝ}
    (ht : 0 ≤ τ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hg : ∀ X, (f X).traceNorm ≤ Real.exp r * X.traceNorm)
    (he : ∀ X, (lindbladSemigroup G τ X - f X).traceNorm ≤ Real.exp r * c * X.traceNorm)
    (n : ℕ) (X : Operator D) :
    (lindbladSemigroup G (n * τ) X - f^[n] X).traceNorm ≤
      n * Real.exp (n * r) * c * X.traceNorm := by
  have hx := Matrix.traceNorm_nonneg X
  induction n with
  | zero => simp [lindbladSemigroup_zero_apply]
  | succ n ih =>
    let Y := lindbladSemigroup G (n * τ) X
    let Z := f^[n] X
    have hsub : lindbladSemigroup G τ (Y - Z) =
        lindbladSemigroup G τ Y - lindbladSemigroup G τ Z :=
      map_sub (lindbladSemigroupMap G τ ht) Y Z
    have h₁ : (lindbladSemigroup G τ (Y - Z)).traceNorm ≤
        n * Real.exp (n * r) * c * X.traceNorm :=
      (flow_le G ht _).trans ih
    have h₂ : (lindbladSemigroup G τ Z - f Z).traceNorm ≤
        Real.exp r * c * (Real.exp (n * r) * X.traceNorm) := by
      rw [Real.exp_nat_mul]
      exact (he Z).trans (mul_le_mul_of_nonneg_left (iterate_le (Real.exp_pos _).le hg n X)
        (by positivity))
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * τ), lindbladSemigroup_add,
      Function.iterate_succ_apply']
    change (lindbladSemigroup G τ Y - f Z).traceNorm ≤ _
    rw [show lindbladSemigroup G τ Y - f Z =
      lindbladSemigroup G τ (Y - Z) + (lindbladSemigroup G τ Z - f Z) by rw [hsub]; abel]
    refine (Matrix.traceNorm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [add_mul (n : ℝ) 1 r, one_mul, add_comm (_ * r), Real.exp_add]
    have hb := mul_le_mul_of_nonneg_right (Real.one_le_exp hr)
      (show 0 ≤ n * Real.exp (n * r) * c * X.traceNorm by positivity)
    linarith

/-- The contribution of an entire run to the induced norm. -/
theorem repeated (G : GKSL D) (f L : Fin m → Operator D → Operator D)
    (n : ℕ) {t τ a b r : ℝ} (ht : 0 ≤ τ) (hτ : n * τ = t)
    (h : ∀ i, Fits (f i) (L i) a b r)
    (hs : ∀ X, ∑ i, L i X = (τ : ℂ) • lindbladMap G X) :
    inducedOneNorm (fun X => lindbladSemigroup G t X - (run f)^[n] X) ≤
      n * Real.exp (n * (m * r)) *
        (τ ^ 2 * lindbladOneNorm G ^ 2 / 2 + passCost m a b) := by
  have hp := pass_fits f L h
  rw [funext hs] at hp
  have hb := hp.2.1
  have hc : 0 ≤ τ ^ 2 * lindbladOneNorm G ^ 2 / 2 + passCost m a b := by positivity
  refine induced_le ?_
  intro X hx
  have he := iterate_distance G ht hp.2.2.1 hc hp.2.2.2.2.2.1 (fit_distance G ht hp) n X
  rw [hτ] at he
  exact he.trans (mul_le_of_le_one_right (by positivity) hx)

end Qatlib.Papers.RepeatedLind23.MainResults.Collision
