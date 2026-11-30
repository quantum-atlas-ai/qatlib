/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdversaryBounds.AdversarySets.Coarsening
public import Qatlib.Papers.SpanProgReich09.MainResults.AdversaryOrder
public import Qatlib.Papers.SpanProgReich09.MainResults.PositiveWitness
public import Qatlib.Papers.SpanProgReich09.MainResults.InvolCounter

@[expose] public section


/-! # Actual coarsening and literal-involution regressions

The strict example uses a three-symbol alphabet, a real nonzero feasible
matrix and its actual operator norm cost. Coarsening loses the positive
adversary value. The counterexample separately validates all old hypotheses.
-/

set_option autoImplicit false

noncomputable section
open Matrix
open scoped Classical ENNReal Matrix.Norms.L2Operator
open Qatlib.Concepts.AdversaryBounds.AdversarySets

namespace QatlibTests.AdversaryCoarse

/-- An injective two-input family uses a genuine three-symbol alphabet. -/
def input (x : Fin 2) (_ : Fin 1) : Fin 3 := ⟨x.val, Nat.lt_trans x.isLt (by decide)⟩

/-- The symmetric off-diagonal matrix is a genuine nonzero adversary witness. -/
def witness : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 0 else 1

/-- The actual filter of the ternary input fixes the adversary witness. -/
theorem witnessFilter (j : Fin 1) :
    witness ⊙ (fun x y => if input x j = input y j then 0 else 1) = witness := by
  ext x y
  change witness x y * (if input x j = input y j then 0 else 1) = witness x y
  fin_cases x <;> fin_cases y <;> norm_num [witness, input]

/-- The witnessed cost vector is the real finite operator norm, with no desired bound assumed. -/
theorem witnessFeasible : Feasible input (fun x : Fin 2 => x)
    (fun _ => ‖witness‖) witness := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    by_cases h : i = j
    · simp [witness, h]
    · simp [witness, h, Ne.symm h]
  · intro x y h
    simp [witness, h]
  · intro j
    rw [witnessFilter]

/-- The nonzero witnessed matrix has strictly positive actual norm. -/
theorem witnessNorm : 0 < ‖witness‖ := by
  apply norm_pos_iff.2
  intro h
  have z := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) h
  norm_num [witness] at z

/-- The signed value for the uncoarsened function is genuinely positive. -/
theorem identityPositive : 0 < signed input (fun x : Fin 2 => x) (fun _ => ‖witness‖) := by
  have h : ENNReal.ofReal ‖witness‖ ≤
      signed input (fun x : Fin 2 => x) (fun _ => ‖witness‖) :=
    le_iSup (fun G : {G : Matrix (Fin 2) (Fin 2) ℝ //
      Feasible input (fun x : Fin 2 => x) (fun _ => ‖witness‖) G} =>
      ENNReal.ofReal ‖G.1‖) ⟨witness, witnessFeasible⟩
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.2 witnessNorm) h

/-- Coarsening is strict on a satisfiable nonconstant finite input family. -/
theorem strictCoarsen :
    signed input (fun _ : Fin 2 => false) (fun _ => ‖witness‖) <
      signed input (fun x : Fin 2 => x) (fun _ => ‖witness‖) := by
  rw [signedConstant]
  exact identityPositive

/-- Empty input sets retain the actual zero constant value even at negative declared costs. -/
theorem emptyValue : signed (fun x : Fin 0 => Fin.elim0 x : Fin 0 → Fin 1 → Fin 3)
    (fun _ => false) (fun _ => -1) = 0 :=
  signedConstant _ false _

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.SpanProgReich09.MainResults.InvolCounter

/-- The full original norm contract specialized to the genuine two-dimensional domain is false. -/
theorem legacyFalse : ¬ (∀ (T : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ)
    (S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (ψ α : Fin 2 → ℂ) (ρ : ℝ), |ρ| < 1 →
    (∑ v, ‖α v‖ ^ 2) = 1 → Tᴴ * T = 1 → S * S = 1 →
    (Tᴴ *ᵥ (S *ᵥ (T *ᵥ α)) = fun v => (ρ : ℂ) * α v) →
    Inner (T *ᵥ α) (S *ᵥ (T *ᵥ α)) = (ρ : ℂ) →
    let c : ℂ := 1 - (ρ : ℂ) - Complex.I * (Real.sqrt (1 - ρ ^ 2) : ℂ)
    let cp : ℂ := 1 - (ρ : ℂ) + Complex.I * (Real.sqrt (1 - ρ ^ 2) : ℂ)
    let αp : Fin 2 × Fin 2 → ℂ := fun p => c * (T *ᵥ α) p + cp * (S *ᵥ (T *ᵥ α)) p
    let αm : Fin 2 × Fin 2 → ℂ := fun p => cp * (T *ᵥ α) p + c * (S *ᵥ (T *ᵥ α)) p
    (‖Inner ψ (Tᴴ *ᵥ αp)‖ ^ 2 / (∑ p, ‖αp p‖ ^ 2) =
      (1 / 2) * ‖Inner ψ α‖ ^ 2) ∧
    (‖Inner ψ (Tᴴ *ᵥ αm)‖ ^ 2 / (∑ p, ‖αm p‖ ^ 2) =
      (1 / 2) * ‖Inner ψ α‖ ^ 2)) := by
  intro h
  have hbad := h embed invol alpha alpha 0 (by norm_num) alphaUnit
    embedIsometry involSquared compressedZero pairingZero
  have hc0 : (Real.sqrt (1 - (0 : ℝ) ^ 2) : ℂ) = 1 := by norm_num
  have hp : Qatlib.Papers.SpanProgReich09.MainResults.InvolCounter.plus =
      (fun p => (1 - Complex.I) * (embed *ᵥ alpha) p +
        (1 + Complex.I) * (invol *ᵥ (embed *ᵥ alpha)) p) := rfl
  apply ratioNotHalf
  rw [hp]
  simpa only [Complex.ofReal_zero, sub_zero, hc0, mul_one] using hbad.1

/-- The missing unitarity condition really fails for the otherwise legal involution. -/
theorem notUnitary : involᴴ * invol ≠ 1 := by
  intro h
  have he := congrArg (fun A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ =>
    A (0,0) (0,0)) h
  norm_num [invol, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat] at he

end QatlibTests.AdversaryCoarse

open Qatlib.Papers.SpanProgReich09.MainResults in
/-- The complete original monotonicity interface is retained, including its redundant cost premise. -/
example {X E F : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (input : X → BitString n) (f : X → E) (g : E → F) (s : Fin n → ℝ)
    (_hs : ∀ j, 0 ≤ s j) :
    advNonneg input (fun x => g (f x)) s ≤ advNonneg input f s ∧
      advGeneral input (fun x => g (f x)) s ≤ advGeneral input f s :=
  Qatlib.Papers.SpanProgReich09.MainResults.adversaryMono input f g s
