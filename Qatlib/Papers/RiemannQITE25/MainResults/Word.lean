/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroundDBrak24.MainResults.AlternatingQueries
public import Qatlib.Papers.RiemannQITE25.MainResults.DBQITERecursion
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Unfolding the DB-QITE circuit

Equations (12) and (14) of arXiv:2504.01065v1 are products in printed
order, acting on the input from the right. The gate vocabulary distinguishes
the original preparation and its inverse, signed Hamiltonian evolutions,
and signed phases on a fixed reference projector. Each step can have a
different size. Counts are taken on the very lists used for evaluation,
before cancellations, parallel scheduling or gate synthesis.
-/

set_option autoImplicit false

namespace Qatlib.Papers.RiemannQITE25.MainResults.Word

open Qatlib.Papers.GroundDBrak24.MainResults.FoldedQueries
open Qatlib.Papers.GroundDBrak24.MainResults.AlternatingQueries
open Qatlib.Papers.RiemannQITE25.MainResults.DBQITERecursion
open Qatlib.Foundations.PureStateMath
open scoped Matrix

/-- The six-factor substitution of Equation (12) with `r = √s`. -/
def gcStep (r : ℝ) (w : List (Gate ℝ)) : List (Gate ℝ) :=
  [.hamiltonian r] ++ w ++ [.diagonal r] ++ adjointWord w ++ [.hamiltonian (-r)] ++ w

/-- The higher-order substitution of Equation (14). Both state-dependent
projectors are implemented by conjugating the same reference phase. -/
def higherStep (φ r : ℝ) (w : List (Gate ℝ)) : List (Gate ℝ) :=
  [.hamiltonian (φ * r)] ++ w ++ [.diagonal (φ * r)] ++ adjointWord w ++
  [.hamiltonian (-r)] ++ w ++ [.diagonal (-((1 + φ) * r))] ++ adjointWord w ++
  [.hamiltonian ((1 - φ) * r)] ++ w

/-- Unfold a sequence of steps beginning with the supplied state preparation. -/
noncomputable def prepareWord (step : ℝ → List (Gate ℝ) → List (Gate ℝ))
    (s : ℕ → ℝ) : ℕ → List (Gate ℝ)
  | 0 => [.warm false]
  | k + 1 => step (Real.sqrt (s k)) (prepareWord step s k)

private theorem count_single (a : Kind) (g : Gate ℝ) :
    count a [g] = if g.kind = a then 1 else 0 := by simp [count]

/-- At level `k` the literal word contains `3^k` original preparations or their
inverses, `3^k - 1` Hamiltonian queries and `(3^k - 1)/2` reference phases. -/
theorem gc_word_counts (s : ℕ → ℝ) (k : ℕ) :
    let w := prepareWord gcStep s k
    count .warm w = 3 ^ k ∧ count .hamiltonian w + 1 = 3 ^ k ∧
      2 * count .diagonal w + 1 = 3 ^ k := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rw [prepareWord, gcStep, pow_succ]
    simp only [count_append, count_adjoint]
    simp only [count_single, Gate.kind, reduceCtorEq, ↓reduceIte]
    omega

/-- The higher-order word has five occurrences of the preceding preparation
per step. Its two reference phases and three simulations have separate counts. -/
theorem higher_word_counts (φ : ℝ) (s : ℕ → ℝ) (k : ℕ) :
    let w := prepareWord (higherStep φ) s k
    count .warm w = 5 ^ k ∧ 4 * count .hamiltonian w + 3 = 3 * 5 ^ k ∧
      2 * count .diagonal w + 1 = 5 ^ k := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rw [prepareWord, higherStep, pow_succ]
    simp only [count_append, count_adjoint]
    simp only [count_single, Gate.kind, reduceCtorEq, ↓reduceIte]
    omega

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Use positive exponent convention `exp(i r H)` as in the paper. -/
noncomputable def pulse {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) :
    Matrix.unitaryGroup ι ℂ :=
  ⟨HamiltonianEvolution H (-r), hamiltonianEvolution_unitary hH _⟩

/-- The matrix underlying a pulse has the exponent in Equations (11)–(14). -/
theorem pulse_matrix {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) :
    (pulse hH r).val = NormedSpace.exp (((r : ℂ) * Complex.I) • H) := by
  change HamiltonianEvolution H (-r) = _
  rw [HamiltonianEvolution, Complex.ofReal_neg, neg_mul_neg, mul_comm]

/-- The adjoint circuit reverses each pulse by negating its duration. -/
theorem pulse_neg {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) :
    pulse hH (-r) = (pulse hH r)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_left
  apply Subtype.ext
  exact hamiltonianEvolution_neg H (-r)

omit [Fintype ι] in
/-- The projector onto the chosen reference address is Hermitian. -/
theorem reference_hermitian (z : ι) : (outer (Pi.single z 1)).IsHermitian :=
  BornBridge.outerProduct_isHermitian _

/-- Execute the literal gate list in the unitary group. The type supplies
unitarity of the preparation at every recursion level. -/
noncomputable def execute {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (z : ι)
    (U : Matrix.unitaryGroup ι ℂ) (w : List (Gate ℝ)) : Matrix.unitaryGroup ι ℂ :=
  evaluate U (pulse (reference_hermitian z)) (pulse hH) w

variable {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (z : ι) (U : Matrix.unitaryGroup ι ℂ)

/-- The reverse word evaluates to the inverse, including the initial unitary. -/
theorem execute_adjoint (w : List (Gate ℝ)) :
    execute hH z U (adjointWord w) = (execute hH z U w)⁻¹ :=
  eval_adjoint U _ _ (pulse_neg (reference_hermitian z)) (pulse_neg hH) w

/-- The executed group-commutator step has the printed product order. -/
theorem execute_gc (w : List (Gate ℝ)) (r : ℝ) :
    let V := execute hH z U w
    execute hH z U (gcStep r w) =
      pulse hH r * V * pulse (reference_hermitian z) r * V⁻¹ * pulse hH (-r) * V := by
  have ha := execute_adjoint hH z U w
  unfold execute at ha ⊢
  simp only [gcStep, evaluate_append, evaluate_hamiltonian, evaluate_diagonal, ha]

/-- The higher-order step uses the same preparation and adjoint twice around
the two reference phases. -/
theorem execute_higher (w : List (Gate ℝ)) (φ r : ℝ) :
    let V := execute hH z U w
    let R := pulse (reference_hermitian z)
    execute hH z U (higherStep φ r w) =
      pulse hH (φ * r) * V * R (φ * r) * V⁻¹ * pulse hH (-r) * V *
        R (-((1 + φ) * r)) * V⁻¹ * pulse hH ((1 - φ) * r) * V := by
  have ha := execute_adjoint hH z U w
  unfold execute at ha ⊢
  simp only [higherStep, evaluate_append, evaluate_hamiltonian, evaluate_diagonal, ha]

/-- At every level of the unfolded program, acting on the reference state
gives exactly the state recursion in Equation (11). -/
theorem gc_word_state (s : ℕ → ℝ) (k : ℕ) :
    let V := execute hH z U (prepareWord gcStep s k)
    let t := (Real.sqrt (s k) : ℂ) * Complex.I
    let ψ := V.val *ᵥ Pi.single z 1
    (execute hH z U (prepareWord gcStep s (k + 1))).val *ᵥ Pi.single z 1 =
      NormedSpace.exp (t • H) *ᵥ NormedSpace.exp (t • outer ψ) *ᵥ
        NormedSpace.exp (-t • H) *ᵥ ψ := by
  intro V t ψ
  rw [prepareWord, execute_gc]
  change ((pulse hH (Real.sqrt (s k))).val * V.val *
    (pulse (reference_hermitian z) (Real.sqrt (s k))).val * V.valᴴ *
    (pulse hH (-Real.sqrt (s k))).val * V.val) *ᵥ Pi.single z 1 = _
  rw [pulse_matrix, pulse_matrix, pulse_matrix, Complex.ofReal_neg, neg_mul]
  exact dbqite_step_implements H V.val (Matrix.mem_unitaryGroup_iff.mp V.property) z t

/-- Conjugating the reference pulse by a preparation realizes a phase on
the prepared state, with the same signed duration. -/
theorem prepared_pulse (V : Matrix.unitaryGroup ι ℂ) (r : ℝ) :
    V.val * (pulse (reference_hermitian z) r).val * V.valᴴ =
      NormedSpace.exp (((r : ℂ) * Complex.I) • outer (V.val *ᵥ Pi.single z 1)) := by
  rw [pulse_matrix, ← exp_conj_unitary _ _ (Matrix.mem_unitaryGroup_iff.mp V.property),
    Matrix.mul_smul, Matrix.smul_mul, outer_conj_mulVec]

/-- The unfolded higher-order step realizes Equation (14) on the entire
register. The paper takes `φ = (√5 - 1) / 2`. The synthesis identity itself
does not require that choice. -/
theorem higher_word_matrix (φ : ℝ) (s : ℕ → ℝ) (k : ℕ) :
    let V := execute hH z U (prepareWord (higherStep φ) s k)
    let r := Real.sqrt (s k)
    let P := outer (V.val *ᵥ Pi.single z 1)
    let B (a : ℝ) := NormedSpace.exp (((a : ℂ) * Complex.I) • P)
    (execute hH z U (prepareWord (higherStep φ) s (k + 1))).val =
      (pulse hH (φ * r)).val * B (φ * r) * (pulse hH (-r)).val *
        B (-((1 + φ) * r)) * (pulse hH ((1 - φ) * r)).val * V.val := by
  intro V r P B
  have he (a : ℝ) : B a = V.val * (pulse (reference_hermitian z) a).val * V.valᴴ :=
    (prepared_pulse z V a).symm
  rw [prepareWord, execute_higher, he, he]
  change (pulse hH (φ * r)).val * V.val * (pulse (reference_hermitian z) (φ * r)).val *
    V.valᴴ * (pulse hH (-r)).val * V.val * (pulse (reference_hermitian z) (-((1 + φ) * r))).val *
    V.valᴴ * (pulse hH ((1 - φ) * r)).val * V.val = _
  simp only [Matrix.mul_assoc]

/-- The total charge is a sum over the executed query word. Each kind may
have its own cost, with inverses charged at the same rate. -/
def charge (warmCost evolutionCost phaseCost : ℕ) (w : List (Gate ℝ)) : ℕ :=
  count .warm w * warmCost + count .hamiltonian w * evolutionCost +
    count .diagonal w * phaseCost

/-- Total cost for the unfolded Equation (12) circuit with arbitrary nonnegative
integer charges. Half-counts are expressed without truncated division. -/
theorem gc_word_charge (s : ℕ → ℝ) (k a b c : ℕ) :
    2 * charge a b c (prepareWord gcStep s k) + (2 * b + c) =
      3 ^ k * (2 * a + 2 * b + c) := by
  obtain ⟨hu, hh, hr⟩ := gc_word_counts s k
  unfold charge
  rw [hu]
  calc
    _ = 3 ^ k * (2 * a) + (count .hamiltonian (prepareWord gcStep s k) + 1) * (2 * b) +
        (2 * count .diagonal (prepareWord gcStep s k) + 1) * c := by ring
    _ = _ := by rw [hh, hr]; ring

end Qatlib.Papers.RiemannQITE25.MainResults.Word
