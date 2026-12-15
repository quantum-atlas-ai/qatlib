/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OracleUseless11.MainResults.Theorem01CyclesInvolutions
public import Qatlib.Concepts.Algebraic.HiddenStructure.HspRecovery.CyclicRecovery.AlgebraicOracle
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# One additive query and a swap measurement for cycles and involutions

[HarrowRosenbaum2011], Theorem 2, Algorithm 2 and Eqs. (1)–(2), prepare the graph state of
the permutation sampled inside the oracle. Swapping the registers overlaps the graph with the
graph of its inverse. For arbitrary permutations the symmetric Born weight counts reciprocal
pairs. It is one for involutions and one half for full cycles of length at least three, and the
same weights hold after averaging uniformly over either nonempty class.
-/

set_option autoImplicit false

namespace Qatlib.Papers.OracleUseless11.MainResults

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Papers.OracleUseless11.MainResults
open scoped BigOperators

/-- The uniform input register in Algorithm 2. -/
noncomputable def uniformPermutationInput (N : ℕ) : QState (Fin N) :=
  fun _ => (Real.sqrt (N : ℝ) : ℂ)⁻¹

/-- The modulus-`N` additive oracle word uses one query. -/
def permutationQueryWord (N : ℕ) : Circuit (Fin N × Fin N) := [Step.query]

/-- Run Algorithm 2's query on its uniform input and zero target. -/
noncomputable def permutationQueryState {N : ℕ} [NeZero N] (π : Equiv.Perm (Fin N)) :
    QState (Fin N × Fin N) :=
  Run (AddOracle π) (permutationQueryWord N) (TensorState (uniformPermutationInput N) (Ket 0))

/-- One modulus-`N` additive query produces exactly the uniform graph amplitudes. -/
theorem permutationQueryState_apply {N : ℕ} [NeZero N] (π : Equiv.Perm (Fin N)) (x y : Fin N) :
    permutationQueryState π (x, y) =
      if y = π x then (Real.sqrt (N : ℝ) : ℂ)⁻¹ else 0 := by
  exact run_addOracle_zero_apply π (uniformPermutationInput N) x y

/-- The symmetric projector `(I + F) / 2` of the swap measurement. -/
noncomputable def symmetricSwapProjector (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (1 / 2 : ℂ) • (1 + Equiv.Perm.permMatrix ℂ (Equiv.prodComm (Fin N) (Fin N)))

/-- The symmetric SWAP outcome is an orthogonal projection. -/
theorem symmetric_swap_projector_spec (N : ℕ) :
    (symmetricSwapProjector N).conjTranspose = symmetricSwapProjector N ∧
      symmetricSwapProjector N * symmetricSwapProjector N = symmetricSwapProjector N := by
  let τ : Equiv.Perm (Fin N × Fin N) := Equiv.prodComm (Fin N) (Fin N)
  have hτ : τ * τ = 1 := by
    apply Equiv.ext
    rintro ⟨x, y⟩
    rfl
  have hs : τ.permMatrix ℂ * τ.permMatrix ℂ = 1 := by
    rw [← Matrix.permMatrix_mul, hτ, Matrix.permMatrix_one]
  constructor
  · simp [symmetricSwapProjector, Equiv.Perm.inv_def]
  · change ((1 / 2 : ℂ) • (1 + τ.permMatrix ℂ)) * ((1 / 2 : ℂ) • (1 + τ.permMatrix ℂ)) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_one, hs]
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, symmetricSwapProjector, τ]
    ring

/-- The swap projector adds an amplitude to the amplitude with the two wires transposed. -/
theorem symmetricSwapProjector_apply (N : ℕ) (ψ : QState (Fin N × Fin N)) (x y : Fin N) :
    ApplyGate (symmetricSwapProjector N) ψ (x, y) = (ψ (x, y) + ψ (y, x)) / 2 := by
  simp only [ApplyGate, symmetricSwapProjector, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.permMatrix_mulVec, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    Function.comp_apply, Equiv.prodComm_apply, Prod.swap]
  ring

/-- The symmetric Born weight after the query, conditional on the sampled permutation. -/
noncomputable def symmetricSwapProb {N : ℕ} [NeZero N] (π : Equiv.Perm (Fin N)) : ℝ :=
  MeasureProb (ApplyGate (symmetricSwapProjector N) (permutationQueryState π)) Finset.univ

/-- The number of ordered reciprocal pairs, counted by their first coordinates. -/
def reciprocalCount {N : ℕ} (π : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.filter fun x => π (π x) = x).card

/-- The squared magnitude of a uniform input amplitude. -/
private theorem uniform_amplitude_weight (N : ℕ) :
    ‖(Real.sqrt (N : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / (N : ℝ) := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg N), one_div]

/-- The uniform input is normalized for nonempty registers. -/
theorem uniform_permutation_input_normalized (N : ℕ) [NeZero N] :
    Normalized (uniformPermutationInput N) := by
  unfold Normalized uniformPermutationInput
  simp only [uniform_amplitude_weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp

/-- Equation (2) for an arbitrary sampled permutation, obtained from the
actual additive query and symmetric swap projector. -/
theorem symmetric_swap_prob_eq {N : ℕ} [NeZero N] (π : Equiv.Perm (Fin N)) :
    symmetricSwapProb π = (1 + (reciprocalCount π : ℝ) / N) / 2 := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let c : ℂ := (Real.sqrt (N : ℝ) : ℂ)⁻¹
  have hc : ‖c‖ ^ 2 = 1 / (N : ℝ) := uniform_amplitude_weight N
  have hc2 : ‖c / 2‖ ^ 2 = 1 / (4 * (N : ℝ)) := by
    rw [norm_div, div_pow, hc]
    norm_num
    ring
  have hentry (x y : Fin N) :
      BornProb (ApplyGate (symmetricSwapProjector N) (permutationQueryState π)) (x, y) =
        ((if y = π x then (1 : ℝ) else 0) + (if x = π y then 1 else 0) +
          2 * (if y = π x ∧ x = π y then 1 else 0)) / (4 * (N : ℝ)) := by
    rw [BornProb, symmetricSwapProjector_apply, permutationQueryState_apply,
      permutationQueryState_apply]
    change ‖((if y = π x then c else 0) + (if x = π y then c else 0)) / 2‖ ^ 2 = _
    by_cases hx : y = π x <;> by_cases hy : x = π y
    · simp only [ite_eq_left hx, ite_eq_left hy, ite_eq_left (And.intro hx hy),
        show (c + c) / 2 = c by ring, hc]
      ring
    · have hxy : ¬ (y = π x ∧ x = π y) := fun h => hy h.2
      simpa only [ite_eq_left hx, ite_eq_right hy, ite_eq_right hxy, add_zero, mul_zero] using hc2
    · have hxy : ¬ (y = π x ∧ x = π y) := fun h => hx h.1
      simpa only [ite_eq_right hx, ite_eq_left hy, ite_eq_right hxy, zero_add, add_zero,
        mul_zero] using hc2
    · simp [hx, hy]
  have hfirst : (∑ x : Fin N, ∑ y : Fin N, if y = π x then (1 : ℝ) else 0) = N := by simp
  have hsecond : (∑ x : Fin N, ∑ y : Fin N, if x = π y then (1 : ℝ) else 0) = N := by
    rw [Finset.sum_comm]
    simp
  have hrecip : (∑ x : Fin N, ∑ y : Fin N,
      if y = π x ∧ x = π y then (1 : ℝ) else 0) = (reciprocalCount π : ℝ) := by
    calc
      _ = ∑ x : Fin N, if π (π x) = x then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro x _
        rw [Finset.sum_eq_single (π x)]
        · simp [eq_comm]
        · intro y _ hy
          simp [hy]
        · simp
      _ = _ := by
        simp [reciprocalCount]
  unfold symmetricSwapProb MeasureProb
  rw [Fintype.sum_prod_type]
  simp only [hentry, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    hfirst, hsecond, hrecip]
  field_simp
  ring

/-- In a full cycle of length greater than two, the square of the permutation has no fixed points. -/
private theorem full_cycle_square_moves {N : ℕ} (hN : 3 ≤ N) {π : Equiv.Perm (Fin N)}
    (hπ : IsFullCycle π) (x : Fin N) : π (π x) ≠ x := by
  have hord : orderOf π = N := by rw [hπ.1.orderOf, hπ.2, Finset.card_univ, Fintype.card_fin]
  have hs : (π ^ 2).support = Finset.univ :=
    (hπ.1.support_pow_of_pos_of_lt_orderOf (n := 2) (by decide) (by omega)).trans hπ.2
  have hx : x ∈ (π ^ 2).support := by rw [hs]; exact Finset.mem_univ _
  simpa only [Equiv.Perm.mem_support, pow_two, Equiv.Perm.mul_apply] using hx

/-- A full cycle of length at least three passes the symmetric test with weight one half. -/
theorem symmetric_swap_prob_cycle {N : ℕ} [NeZero N] (hN : 3 ≤ N) {π : Equiv.Perm (Fin N)}
    (hπ : IsFullCycle π) : symmetricSwapProb π = 1 / 2 := by
  rw [symmetric_swap_prob_eq]
  simp [reciprocalCount, full_cycle_square_moves hN hπ]

/-- A fixed-point-free involution passes the symmetric test with certainty. -/
theorem symmetric_swap_prob_involution {N : ℕ} [NeZero N] {π : Equiv.Perm (Fin N)}
    (hπ : IsFixedPointFreeInvolution π) : symmetricSwapProb π = 1 := by
  have hfix (x : Fin N) : π (π x) = x := by
    simpa [Equiv.Perm.mul_apply] using congrArg (fun τ : Equiv.Perm (Fin N) => τ x) hπ.1
  rw [symmetric_swap_prob_eq]
  simp only [reciprocalCount, hfix, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [div_self hn]
  norm_num

/-- The outcome probability after the oracle averages uniformly over the sampled class. -/
noncomputable def uniformClassSymmetricProb {N : ℕ} [NeZero N]
    (P : Equiv.Perm (Fin N) → Prop) : ℝ := by
  classical
  exact (∑ π : {π : Equiv.Perm (Fin N) // P π}, symmetricSwapProb π.val) /
    (Fintype.card {π : Equiv.Perm (Fin N) // P π} : ℝ)

/-- Averaging a constant conditional probability over a nonempty permutation class preserves it. -/
private theorem uniform_class_prob_const {N : ℕ} [NeZero N]
    (P : Equiv.Perm (Fin N) → Prop) [Nonempty {π : Equiv.Perm (Fin N) // P π}]
    (c : ℝ) (h : ∀ π, P π → symmetricSwapProb π = c) : uniformClassSymmetricProb P = c := by
  classical
  unfold uniformClassSymmetricProb
  have heq (π : {π : Equiv.Perm (Fin N) // P π}) : symmetricSwapProb π.val = c := h π.val π.property
  simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card {π : Equiv.Perm (Fin N) // P π} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Algorithm 2 makes one query. Its `INV` decision is certain on the involution
oracle and has probability one half on the cycle oracle. -/
theorem one_query_swap_separation (N : ℕ) (hN : 3 ≤ N) [NeZero N]
    [Nonempty {π : Equiv.Perm (Fin N) // IsFullCycle π}]
    [Nonempty {π : Equiv.Perm (Fin N) // IsFixedPointFreeInvolution π}] :
    QueryCount (permutationQueryWord N) = 1 ∧
      uniformClassSymmetricProb (IsFullCycle (Y := Fin N)) = 1 / 2 ∧
      uniformClassSymmetricProb (IsFixedPointFreeInvolution (Y := Fin N)) = 1 := by
  refine ⟨rfl, uniform_class_prob_const _ _ (fun _ => symmetric_swap_prob_cycle hN), ?_⟩
  exact uniform_class_prob_const _ _ (fun _ => symmetric_swap_prob_involution)

end Qatlib.Papers.OracleUseless11.MainResults
