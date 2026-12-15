/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Search.Walks.WalkSearch.Spectral.SzegedySpectral
public import Qatlib.Papers.AdiabPageRank12.Hamiltonian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reversible Google matrices and the Szegedy discriminant

For a positive stationary vector satisfying detailed balance, its entrywise
square root intertwines the discriminant with the column-stochastic walk.
The corresponding walk Hamiltonian has the square-root encoding as its
zero-energy vector. This provides a reversible walk comparison for
[GarneroneZanardiLidar2012PageRank], Eq. (6).
-/

@[expose] public section

namespace Qatlib.Papers.AdiabPageRank12

open Matrix
open Qatlib.Concepts.WalkSearch.Spectral
open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι]

/-- Detailed balance in the column-stochastic convention. -/
def Reversible (G : Matrix ι ι ℝ) (p : ι → ℝ) : Prop :=
  ∀ i j : ι, G i j * p j = G j i * p i

/-- Weight a discriminant vector by the square roots of the stationary probabilities. -/
noncomputable def weightByRoot (p x : ι → ℝ) : ι → ℝ :=
  fun i => Real.sqrt (p i) * x i

omit [Fintype ι] in
private theorem weight_injective {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    Function.Injective (weightByRoot p) := by
  intro x y h
  funext i
  exact mul_left_cancel₀ (Real.sqrt_ne_zero'.mpr (hp i)) (congrFun h i)

/-- Multiplication by the square-root diagonal turns the discriminant action into the Google
matrix action. -/
theorem discriminant_intertwines {G : Matrix ι ι ℝ} {p : ι → ℝ}
    (hG : ∀ i j, 0 ≤ G i j) (hp : ∀ i, 0 ≤ p i) (hDB : Reversible G p) (x : ι → ℝ) :
    weightByRoot p (SzegedyDiscriminant G *ᵥ x) = G *ᵥ weightByRoot p x := by
  funext i
  simp only [weightByRoot, mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hentry : Real.sqrt (p i) * Real.sqrt (G i j * G j i) = G i j * Real.sqrt (p j) := by
    apply (sq_eq_sq₀ (by positivity) (mul_nonneg (hG i j) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (hp i), Real.sq_sqrt (hp j),
      Real.sq_sqrt (mul_nonneg (hG i j) (hG j i))]
    calc
      p i * (G i j * G j i) = G i j * (G j i * p i) := by ring
      _ = G i j * (G i j * p j) := by rw [hDB i j]
      _ = G i j ^ 2 * p j := by ring
  change Real.sqrt (p i) * (Real.sqrt (G i j * G j i) * x j) =
    G i j * (Real.sqrt (p j) * x j)
  rw [← mul_assoc, hentry, mul_assoc]

/-- The squared norm of the square-root encoding equals the stationary mass. -/
theorem root_encoding_normalized {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hMass : mass p = 1) :
    (fun i => Real.sqrt (p i)) ⬝ᵥ (fun i => Real.sqrt (p i)) = 1 := by
  simpa only [dotProduct, ← sq, Real.sq_sqrt (hp _), mass] using hMass

variable [DecidableEq ι]

/-- The reversible walk Hamiltonian is the identity minus the discriminant. -/
noncomputable def walkHamiltonian (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - SzegedyDiscriminant G

/-- The square-root encoding of a positive reversible stationary vector has zero walk energy. -/
theorem walk_ground {G : Matrix ι ι ℝ} {p : ι → ℝ} (hG : ∀ i j, 0 ≤ G i j)
    (hp : ∀ i, 0 < p i) (hDB : Reversible G p) (hStat : G *ᵥ p = p) :
    walkHamiltonian G *ᵥ (fun i => Real.sqrt (p i)) = 0 := by
  have hroot : weightByRoot p (fun i => Real.sqrt (p i)) = p := by
    funext i
    exact Real.mul_self_sqrt (hp i).le
  have hfixed : SzegedyDiscriminant G *ᵥ (fun i => Real.sqrt (p i)) = (fun i => Real.sqrt (p i)) := by
    apply weight_injective hp
    rw [discriminant_intertwines hG (fun i => (hp i).le) hDB, hroot, hStat]
  rw [walkHamiltonian, sub_mulVec, one_mulVec, hfixed, sub_self]

/-- For a reversible damped Google matrix, every nonzero walk eigenvalue is at least
the undamped fraction `1 - a`. -/
theorem walk_eigenvalue_ge {P : Matrix ι ι ℝ} (hP : P ∈ colStochastic ℝ ι)
    {q p x : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hqMass : mass q = 1)
    {a E : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (hp : ∀ i, 0 < p i)
    (hDB : Reversible (googleMatrix P q a) p) (hx : x ≠ 0) (hE : E ≠ 0)
    (heig : walkHamiltonian (googleMatrix P q a) *ᵥ x = E • x) : 1 - a ≤ E := by
  let G := googleMatrix P q a
  have hNonneg : ∀ i j, 0 ≤ G i j :=
    fun _ _ => nonneg_of_mem_colStochastic (google_mem_col_stochastic hP hq hqMass ha ha₁.le)
  have hsub : x - SzegedyDiscriminant G *ᵥ x = E • x := by
    simpa only [walkHamiltonian, sub_mulVec, one_mulVec, G] using heig
  have hD : SzegedyDiscriminant G *ᵥ x = (1 - E) • x := by
    rw [sub_smul, one_smul, ← hsub, sub_sub_cancel]
  have hweight : weightByRoot p ((1 - E) • x) = (1 - E) • weightByRoot p x := by
    funext i
    simp only [weightByRoot, Pi.smul_apply, smul_eq_mul]
    ring
  have hu : weightByRoot p x ≠ 0 := by
    intro h
    apply hx
    apply weight_injective hp
    rw [h]
    funext i
    simp [weightByRoot]
  have hGE : G *ᵥ weightByRoot p x = (1 - E) • weightByRoot p x := by
    rw [← discriminant_intertwines hNonneg (fun i => (hp i).le) hDB, hD, hweight]
  have hDifferent : 1 - E ≠ 1 := by
    intro h
    exact hE (by linarith)
  have habs := google_eigenvalue_abs_le hP hq hqMass ha ha₁.le hu hDifferent hGE
  linarith [le_abs_self (1 - E)]

end Qatlib.Papers.AdiabPageRank12
