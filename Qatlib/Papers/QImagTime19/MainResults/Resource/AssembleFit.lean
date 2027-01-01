/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.LocalSystem

@[expose] public section

/-!
# Assembling and solving the dense Pauli system

For each input operator P compute Pρ once. Each Gram entry is then
a trace pairing with another Pauli word, using only a double sum.
For the right-hand side compute Yρ once. In the scalar accounting,
a complex product uses four real products and two sums, a complex
addition uses two sums and real and imaginary projections are free.
The starting data are the local matrices ρ, Y and the Pauli table.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.AssembleFit

open Matrix DenseElimination PauliTable

variable {I J : Type} [Fintype I] [Fintype J]

/-- Table of independently evaluated complex matrix entries. -/
def grid (f : I → J → Run ℂ) : Run (Matrix I J ℂ) :=
  let a := tabulate fun i => tabulate (f i)
  ⟨Matrix.of a.value,a.work⟩

/-- One complex multiplication, including both cross terms. -/
def mul (x y : ℂ) : Run ℂ := ⟨x*y,6⟩

/-- Sum the results of a finite family, accumulating from zero. -/
def accumulate (f : I → Run ℂ) : Run ℂ :=
  (tabulate f).bind fun z => ⟨∑ i, z i, 2 * Fintype.card I⟩

def product (A B : Matrix I I ℂ) : Run (Matrix I I ℂ) :=
  grid fun i j => accumulate fun k => mul (A i k) (B k j)

theorem product_value (A B : Matrix I I ℂ) :
    (product A B).value = A * B := by
  ext i j
  rfl

theorem product_work (A B : Matrix I I ℂ) :
    (product A B).work = 8 * Fintype.card I ^ 3 := by
  simp [product, grid, accumulate, Run.bind, tabulate, mul]
  ring

/-- Evaluate a trace of a product without materializing off-diagonal entries. -/
def pair (A B : Matrix I I ℂ) : Run ℂ :=
  accumulate fun i => accumulate fun j => mul (A i j) (B j i)

theorem pair_value (A B : Matrix I I ℂ) :
    (pair A B).value = (A * B).trace := rfl

theorem pair_work (A B : Matrix I I ℂ) :
    (pair A B).work = 8 * Fintype.card I ^ 2 + 2 * Fintype.card I := by
  simp [pair, accumulate, Run.bind, tabulate, mul]
  ring

/-- Scalar Gram entry or right-hand side with the real projection
and signed factor of two. -/
def component (f : ℂ → ℝ) (c : ℝ) (A B : Matrix I I ℂ) : Run ℝ :=
  (pair A B).bind fun x => ⟨c * f x, 1⟩

/-- The matrix products are shared between entries and are charged
even if the coefficient matrix is singular. -/
def evaluate (P : J → Matrix I I ℂ) (ρ Y : Matrix I I ℂ) : Run (J → ℝ) :=
  (tabulate fun j => product (P j) ρ).bind fun X =>
  (product Y ρ).bind fun Z =>
  (build fun i j => component Complex.re 2 (P i) (X j)).bind fun G =>
  (tabulate fun i => component Complex.im (-2) (P i) Z).bind fun b =>
    ComputedFit.compute G b

theorem evaluate_value {N : ℕ} (T : Finset (Fin N)) (ρ Y : Matrix (T → Bool) (T → Bool) ℂ) :
    (evaluate (test T) ρ Y).value = LocalSystem.solution T ρ Y := by
  simp only [evaluate, Run.bind, tabulate, build, component, pair_value, product_value]
  rfl

/-- Explicit cost with d local basis states and p generators. -/
def bound (d p : ℕ) := (p+1) * (8*d^3) + (p*p+p) * (8*d^2+2*d+1) + 14*p^3

private theorem component_work (f : ℂ → ℝ) (c : ℝ) (A B : Matrix I I ℂ) :
    (component f c A B).work = 8 * Fintype.card I ^ 2 + 2 * Fintype.card I + 1 := by
  rw [component,Run.bind]
  simp only [pair_work]

/-- Charge the complete algorithm, including the singular-system solve. -/
theorem evaluate_work (P : J → Matrix I I ℂ) (ρ Y : Matrix I I ℂ) :
    (evaluate P ρ Y).work ≤ bound (Fintype.card I) (Fintype.card J) := by
  let X := (tabulate fun j => product (P j) ρ).value
  let Z := (product Y ρ).value
  let G := (build fun i j => component Complex.re 2 (P i) (X j)).value
  let b := (tabulate fun i => component Complex.im (-2) (P i) Z).value
  have hc := ComputedFit.cost G b
  unfold G b X Z at hc
  simp only [evaluate,Run.bind,build,tabulate,product_work,component_work,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at *
  unfold bound
  linarith only [hc]

end Qatlib.Papers.QImagTime19.MainResults.Resource.AssembleFit
