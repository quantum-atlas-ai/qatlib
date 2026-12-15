/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DiscreteClock22.MainResults.GaussianMesh
public import Qatlib.Papers.DiscreteClock22.MainResults.ClockTrotter
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.TimeOrdered.TimeOrderedConsumers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuous evolution from a sampled discrete-clock Hamiltonian

The ideal word in [DiscreteClock22], Theorem 8 is a product of evolutions
under the Hamiltonian frozen at successive clock centers. When those
centers store the left samples of a continuous system field, the
time-ordered freezing bound controls the final comparison. The clock
window, mesh transport, Lie splitting, and time sampling are charged
in separate terms.
-/

set_option autoImplicit false

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LchsSimulation.TimeOrdered
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Papers.DiscreteClock22.MainResults

variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [NeZero N] in
private theorem run_clock_sampled (H : ZMod N → Matrix ι ι ℂ)
    (K : ℝ → Matrix ι ι ℂ) (τ : ℝ) (c : ZMod N) (m : ℤ) (ψ : QState ι)
    (L : ℕ) (hK : ∀ j < L, H (clockCenter c m j) = K ((j : ℝ) * τ)) :
    Run 1 ((List.range L).map (fun j : ℕ => Step.gate (HamiltonianEvolution (K ((j : ℝ) * τ)) τ))) ψ =
      clockIdeal H τ c m ψ L := by
  induction L with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ, List.map_append, run_append,
      ih (fun i hi => hK i (hi.trans j.lt_succ_self)), clockIdeal, hK j j.lt_succ_self]
    simp only [List.map_singleton, Run, ApplyGate]

omit [NeZero N] in
/-- The system word obtained by following the sampled grid centers
approximates the continuous time-ordered system evolution. -/
theorem clock_sample_error (H : ZMod N → Matrix ι ι ℂ) (K : ℝ → Matrix ι ι ℂ)
    (hKc : Continuous K) (hKh : ∀ u, (K u).IsHermitian) (τ D : ℝ)
    (hτ : 0 ≤ τ) (hD : 0 ≤ D) (c : ZMod N) (m : ℤ) (ψ : QState ι) (L : ℕ) (hL : 0 < L)
    (hK : ∀ j < L, H (clockCenter c m j) = K ((j : ℝ) * τ))
    (hLip : ∀ u ∈ Set.Icc (0 : ℝ) ((L : ℝ) * τ),
      ∀ v ∈ Set.Icc (0 : ℝ) ((L : ℝ) * τ), ‖K u - K v‖ ≤ D * |u - v|) :
    ‖toEuclidean_fromVec (clockIdeal H τ c m ψ L -
      orderedEvolution (fun u => Complex.I • K u) 0 ((L : ℝ) * τ) *ᵥ ψ)‖ ≤
      ((L : ℝ) * (D * τ ^ 2 / 2)) * ‖toEuclidean_fromVec ψ‖ := by
  let T : ℝ := (L : ℝ) * τ
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hT : T / (L : ℝ) = τ := by dsimp only [T]; field_simp
  have hstep (j : ℕ) : (j : ℝ) * T / (L : ℝ) = (j : ℝ) * τ := by
    rw [mul_div_assoc, hT]
  have hword : sampledEvolutionWord K T L =
      (List.range L).map (fun j : ℕ => Step.gate (HamiltonianEvolution (K ((j : ℝ) * T / L)) (T / L))) := by
    change ((List.range L).flatMap (fun j : ℕ => [(j : ℝ)])).map _ = _
    rw [← List.map_eq_flatMap, List.map_map]
    rfl
  have hr : Run 1 (sampledEvolutionWord K T L) ψ = clockIdeal H τ c m ψ L := by
    simpa only [hword, hstep, hT] using run_clock_sampled H K τ c m ψ L hK
  have h := (ordered_sampled_program_error_and_cost ι K T D L hKc hKh
    (mul_nonneg hLr.le hτ) hD hL hLip).2.2.2 ψ
  rw [hr] at h
  have ht : D * T ^ 2 / (2 * (L : ℝ)) = (L : ℝ) * (D * τ ^ 2 / 2) := by
    dsimp only [T]
    field_simp
  rwa [ht] at h

/-- The full finite-clock comparison to continuous system evolution
includes the shifted Gaussian, the synchronized sampling times, and all
four error budgets. There is one system sample per physical split step. -/
theorem clock_continuous_error (H : ZMod N → Matrix ι ι ℂ) (hH : ∀ j, (H j).IsHermitian)
    (K : ℝ → Matrix ι ι ℂ) (hKc : Continuous K) (hKh : ∀ u, (K u).IsHermitian)
    (ψ : QState ι) {δ σ C M D : ℝ} (c : ZMod N) (r : ℕ) (m : ℤ) (hm : 0 ≤ m)
    (hδ : 0 < δ) (hσ : 0 < σ) (hlo : 2 ≤ σ / δ) (hhi : σ / δ ≤ (N : ℝ))
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hD : 0 ≤ D) (hN : 6 ≤ N)
    (hstep : ∀ j, ‖H (j + 1) - H j‖ ≤ C * δ) (hbound : ∀ j, ‖H j‖ ≤ M)
    (L : ℕ) (hL : 0 < L)
    (hK : ∀ j < L, H (clockCenter c m j) = K ((j : ℝ) * ((m : ℝ) * δ)))
    (hLip : ∀ u ∈ Set.Icc (0 : ℝ) ((L : ℝ) * ((m : ℝ) * δ)),
      ∀ v ∈ Set.Icc (0 : ℝ) ((L : ℝ) * ((m : ℝ) * δ)), ‖K u - K v‖ ≤ D * |u - v|) :
    let τ := (m : ℝ) * δ
    let g := gaussState δ σ (clockCenter c m L)
    dist (toEuclidean_fromVec
      (HamiltonianEvolution (clockHamiltonian H δ) ((L : ℝ) * τ) *ᵥ
        TensorState ψ (gaussState δ σ c)))
      (toEuclidean_fromVec (TensorState
        (orderedEvolution (fun u => Complex.I • K u) 0 ((L : ℝ) * τ) *ᵥ ψ) g)) ≤
      (L : ℝ) * (τ ^ 2 / 2 * C + Real.sqrt (clockWindowError τ δ σ C M r) +
        Real.sqrt (meshMoveBudget N δ σ m) + D * τ ^ 2 / 2) * ‖toEuclidean_fromVec ψ‖ := by
  let τ := (m : ℝ) * δ
  let g := gaussState δ σ (clockCenter c m L)
  let u := clockIdeal H τ c m ψ L
  let v := orderedEvolution (fun u => Complex.I • K u) 0 ((L : ℝ) * τ) *ᵥ ψ
  let a := toEuclidean_fromVec
    (HamiltonianEvolution (clockHamiltonian H δ) ((L : ℝ) * τ) *ᵥ TensorState ψ (gaussState δ σ c))
  let b := toEuclidean_fromVec (TensorState u g)
  let d := toEuclidean_fromVec (TensorState v g)
  let W := Real.sqrt (clockWindowError τ δ σ C M r)
  let S := Real.sqrt (meshMoveBudget N δ σ m)
  let B := τ ^ 2 / 2 * C
  let F := D * τ ^ 2 / 2
  have hs : (∑ j ∈ Finset.range L, (W + Real.sqrt (clockMoveError δ σ (clockCenter c m j) m))) ≤
      (L : ℝ) * (W + S) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range L, (W + S) := by
        refine Finset.sum_le_sum fun j _ => add_le_add le_rfl (Real.sqrt_le_sqrt ?_)
        exact gauss_spectral_mesh δ σ (clockCenter c m j) m hδ hσ hlo hhi hN
      _ = _ := by simp [mul_add]
  have hab : dist a b ≤ (L : ℝ) * (B + W + S) * ‖toEuclidean_fromVec ψ‖ := by
    refine (clock_coupled_error H hH ψ c r m hδ hσ hlo hhi hC hM hstep hbound L).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (add_le_add (le_refl ((L : ℝ) * B)) hs).trans_eq (by ring)
  have hbd : dist b d ≤ (L : ℝ) * F * ‖toEuclidean_fromVec ψ‖ := by
    dsimp only [b,d]
    rw [dist_eq_norm]
    change ‖WithLp.toLp 2 (TensorState u g) - WithLp.toLp 2 (TensorState v g)‖ ≤ _
    rw [← WithLp.toLp_sub]
    have he : TensorState u g - TensorState v g = TensorState (u - v) g := by
      funext z
      exact (sub_mul _ _ _).symm
    rw [he]
    change ‖toEuclidean_fromVec (TensorState (u - v) g)‖ ≤ _
    rw [clock_input_norm]
    apply clock_sample_error H K hKc hKh τ D (mul_nonneg (by exact_mod_cast hm : (0 : ℝ) ≤ m) hδ.le)
      hD c m ψ L hL hK hLip
  change dist a d ≤ (L : ℝ) * (B + W + S + F) * ‖toEuclidean_fromVec ψ‖
  exact ((dist_triangle a b d).trans (add_le_add hab hbd)).trans_eq (by ring)

end Qatlib.Papers.DiscreteClock22.MainResults
