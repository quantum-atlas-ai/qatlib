/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module


public import Qatlib.Papers.AdiabaticFail05.MainResults.ProjectorDriver
public import Qatlib.Papers.AdiabaticFail05.MainResults.ScrambledDistance
import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.TimeOrdered.TimeOrderedConsumers
import Qatlib.Concepts.Search.Amplitude.AmplitudeSearch.AnalogOverlap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A constant-time search when the RMS cost grows

Theorem 2 of [FarhiGoldstoneGutmannNagaj2008] retains the denominator
`h*`. To see the role of this scale in the discussion after Eq. (17),
choose cost `√N` away from the marked label and a driver of matching
scale. A scalar energy shift reduces the evolution to the library's
analog search Hamiltonian. Every permutation succeeds at time `π/2`.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabaticFail05.MainResults.GrowingCost

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Papers.AnalogDigital96.MainResults
open Qatlib.Papers.AnalogDigital96.MainResults.AnalogSearch
open Qatlib.Concepts.LchsSimulation.TimeOrdered
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]

/-- One zero and `N-1` equal excited energies. -/
def cost (i : Fin N) : ℝ := if i = 0 then 0 else Real.sqrt N

/-- The same driver for every unknown permutation. -/
def driver (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (Real.sqrt N : ℂ) • uniformPenalty N

/-- A constant schedule of strength one and a uniform initial state. -/
def run (π : Equiv.Perm (Fin N)) : ℝ → QState (Fin N) :=
  evolve (scrambledHamiltonian (fun _ => driver N) (fun _ => 1) cost π) (Uniform (Fin N))

/-- All excited costs are positive, with root-mean-square `√N`. -/
theorem cost_spec (hN : 1 < N) :
    cost (0 : Fin N) = 0 ∧ (∀ i : Fin N, i ≠ 0 → 0 < cost i) ∧
      rmsCost (cost (N := N)) = Real.sqrt N := by
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  refine ⟨by simp [cost], fun i hi => by simp [cost, hi]; positivity, ?_⟩
  have he : (∑ i : Fin N, cost i ^ 2) = ((N:ℝ)-1) * N := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin N))]
    have hstep := Finset.sum_congr (s₂ := Finset.univ.erase (0 : Fin N)) rfl
      (f := fun i => cost i ^ 2) (g := fun _ => (N:ℝ))
      (fun i hi => by simp [cost, Finset.ne_of_mem_erase hi])
    rw [hstep, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub hN.le]
    simp [cost]
  rw [rmsCost, he, mul_div_cancel_left₀ _ (sub_pos.mpr hn).ne']

private theorem cost_matrix (π : Equiv.Perm (Fin N)) :
    scrambledCost cost π = (Real.sqrt N : ℂ) •
      (1 - outerProduct (Qatlib.Foundations.PureStateMath.Ket (π 0))) := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = π 0 <;>
      simp [scrambledCost, cost, π.symm_apply_eq, hi, outerProduct,
        Qatlib.Foundations.PureStateMath.Ket]
  · by_cases hi : i = π 0
    · have hj : j ≠ π 0 := fun h => hij (hi.trans h.symm)
      simp [scrambledCost, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij,
        outerProduct, Qatlib.Foundations.PureStateMath.Ket, hj]
    · simp [scrambledCost, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij,
        outerProduct, Qatlib.Foundations.PureStateMath.Ket, hi]

omit [NeZero N] in
private theorem shifted (A : Matrix (Fin N) (Fin N) ℂ) (c t : ℝ) (v : QState (Fin N)) :
    HamiltonianEvolution ((c:ℂ) • 1 + A) t *ᵥ v =
      Complex.exp (-Complex.I * (t:ℂ) * c) • (HamiltonianEvolution A t *ᵥ v) := by
  rw [HamiltonianEvolution, smul_add, smul_smul, Matrix.exp_add_of_commute _ _
    ((Commute.one_left _).smul_left _), ← mulVec_mulVec]
  exact matrix_exp_mulVec_of_eigen _ _ _ (by rw [smul_mulVec, one_mulVec])

private theorem model (π : Equiv.Perm (Fin N)) :
    scrambledHamiltonian (fun _ => driver N) (fun _ => 1) cost π =
      fun _ => ((2 * Real.sqrt N : ℝ) : ℂ) • 1 +
        analogHamiltonian (-Real.sqrt N) (Uniform (Fin N)) (Qatlib.Foundations.PureStateMath.Ket (π 0)) := by
  funext t
  rw [scrambledHamiltonian, driver, uniformPenalty, cost_matrix, analogHamiltonian,
    Complex.ofReal_one, one_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg]
  module

/-- The common driver is Hermitian and annihilates the uniform input. -/
theorem driver_spec (N : ℕ) [NeZero N] :
    (driver N).IsHermitian ∧ driver N *ᵥ Uniform (Fin N) = 0 := by
  have hn : Normalized (Uniform (Fin N)) := normalized_uniform Fintype.card_pos
  refine ⟨(isHermitian_one.sub (outerProduct_isHermitian _)).smul
    (by simp [IsSelfAdjoint, RCLike.star_def]), ?_⟩
  rw [driver, uniformPenalty, smul_mulVec, sub_mulVec, one_mulVec, outerProduct_mulVec,
    inner_self_eq_one hn, one_smul, sub_self, smul_zero]

/-- For every permutation the marked-state probability of the actual
ordered propagator is one at time `π/2`. This is compatible with Theorem 2
because `h* = √N` for `N > 1`. -/
theorem perfect (π : Equiv.Perm (Fin N)) :
    BornProb (run π (Real.pi/2)) (π 0) = 1 := by
  let s := Uniform (Fin N)
  let w := Qatlib.Foundations.PureStateMath.Ket (π 0)
  let x := (Real.sqrt N)⁻¹
  let t := Real.pi/2
  have hs : Normalized s := normalized_uniform Fintype.card_pos
  have hw : Normalized w := normalized_ket _
  have hsw : Qatlib.Foundations.PureStateMath.Inner s w = (x:ℂ) := by
    simp [inner_apply, s, w, Uniform, Qatlib.Foundations.PureStateMath.Ket, x]
  have hx : -Real.sqrt N * x * t = -(Real.pi/2) := by
    have h : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    unfold x t
    field_simp
  have he := analog_search_probability (-Real.sqrt N) x t s w hs hw hsw
  rw [hx, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two] at he
  have hk (v : QState (Fin N)) : Qatlib.Foundations.PureStateMath.Inner w v = v (π 0) := by
    simp [inner_apply, w, Qatlib.Foundations.PureStateMath.Ket]
  rw [hk] at he
  have hz (a : ℝ) : ‖Complex.exp (-Complex.I * (t:ℂ) * a)‖ = 1 := by
    rw [show -Complex.I * (t:ℂ) * a = ((-(t*a) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [BornProb, run, model, evolve, orderedEvolution_constant_hamiltonian, sub_zero, shifted,
    Pi.smul_apply, norm_smul, hz, one_mul]
  simpa only [neg_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, neg_sq, one_pow]
    using he

end Qatlib.Papers.AdiabaticFail05.MainResults.GrowingCost
