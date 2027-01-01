/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Independent.Register
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The legal-string program and its readout

In Eqs. (41) and (42), write n = p − 1 for the number of phase
gates. There are n + 1 unrestricted walk times. Both the input
and every possible outcome belong to the legal register.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Independent

open Matrix
open Qatlib.Papers.QAOADepthCut22.MainResults.Circuit (evolve evolve_unitary)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type} [Fintype V] (G : SimpleGraph V) {n : ℕ}

/-- The basis ket of the empty independent set. -/
def start : Legal G → ℂ := Pi.single (empty G) 1

/-- The starting ket has unit norm. -/
theorem start_unit : star (start G) ⬝ᵥ start G = 1 := by
  simp [start,dotProduct,Pi.single_apply]

/-- Equation (41). Each extra phase is followed by one more walk. -/
def program : (n : ℕ) → (Fin (n+1) → ℝ) → (Fin n → ℝ) → Matrix (Legal G) (Legal G) ℂ
  | 0, b, _ => evolve (b 0) (mixer G)
  | n+1, b, γ =>
    evolve (b (Fin.last (n+1))) (mixer G) * evolve (γ (Fin.last n)) (driver G) *
      program n (fun i => b i.castSucc) (fun i => γ i.castSucc)

/-- Any number of alternating gates preserves normalization. -/
theorem program_unitary (b : Fin (n+1) → ℝ) (γ : Fin n → ℝ) :
    program G n b γ ∈ unitaryGroup (Legal G) ℂ := by
  induction n with
  | zero => exact evolve_unitary _ (mixer_hermitian G)
  | succ n ih =>
    rw [program]
    exact (unitaryGroup _ _).mul_mem ((unitaryGroup _ _).mul_mem
      (evolve_unitary _ (mixer_hermitian G)) (evolve_unitary _ (driver_hermitian G))) (ih _ _)

/-- The state of Eq. (41) on the legal basis. -/
def state (b : Fin (n+1) → ℝ) (γ : Fin n → ℝ) := program G n b γ *ᵥ start G

/-- For p = 1 the algorithm is the walk from the empty vertex alone. -/
theorem one_walk (b : Fin 1 → ℝ) (γ : Fin 0 → ℝ) :
    state G b γ = evolve (b 0) (mixer G) *ᵥ start G := rfl

/-- Probability of a particular independent set. -/
def probability (b : Fin (n+1) → ℝ) (γ : Fin n → ℝ) (x : Legal G) : ℝ :=
  ‖state G b γ x‖ ^ 2

/-- Squared amplitude as a product in the complex register. -/
theorem probability_coe (b : Fin (n+1) → ℝ) (γ : Fin n → ℝ) (x : Legal G) :
    (probability G b γ x : ℂ) = star (state G b γ x) * state G b γ x := by
  rw [probability,Complex.ofReal_pow,Complex.star_def,Complex.conj_mul']

/-- Measurement on the legal register has total probability one. -/
theorem probability_total (b : Fin (n+1) → ℝ) (γ : Fin n → ℝ) :
    ∑ x, probability G b γ x = 1 := by
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  simp only [probability_coe]
  change star (state G b γ) ⬝ᵥ state G b γ = 1
  rw [state,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    show (program G n b γ)ᴴ * program G n b γ = 1 from (program_unitary G b γ).1,
    Matrix.one_mulVec,start_unit]

/-- The legal outcome distribution used for estimating the objective. -/
def law (b : Fin (n+1) → ℝ) (γ : Fin n → ℝ) : FinDist (Legal G) where
  prob := probability G b γ
  nonneg := fun _ => sq_nonneg _
  sum_one := probability_total G b γ

/-- Equation (42) as the mean size of the measured independent set. -/
def mean (b : Fin (n+1) → ℝ) (γ : Fin n → ℝ) := (law G b γ).expect (cost G)

/-- Equality with the operator expression of Eq. (42). -/
theorem mean_eq (b : Fin (n+1) → ℝ) (γ : Fin n → ℝ) :
    (mean G b γ : ℂ) = star (state G b γ) ⬝ᵥ (driver G *ᵥ state G b γ) := by
  change ((∑ x, probability G b γ x * cost G x : ℝ) : ℂ) = _
  rw [Complex.ofReal_sum,driver,dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.ofReal_mul,probability_coe,Pi.star_apply,Matrix.mulVec_diagonal]
  ring

/-- A pointwise bound on legal set size is also a bound on its mean. -/
theorem mean_le (b : Fin (n+1) → ℝ) (γ : Fin n → ℝ) {u : ℝ}
    (h : ∀ x, cost G x ≤ u) : mean G b γ ≤ u := by
  have hw := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (h x) ((law G b γ).nonneg x)
  rw [← Finset.sum_mul,(law G b γ).sum_one,one_mul] at hw
  exact hw

end Qatlib.Papers.QAOAOrig14.MainResults.Independent
