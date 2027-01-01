/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.TableSplit.Upper
public import Qatlib.Papers.LindbladSim16.MainResults.TableSplit.Lower

@[expose] public section

/-!
# Matching gate complexity of the equal-rate Pauli table families
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.TableSplit

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.GateBound

variable {W I J : Type} {n m a b k g : ℕ} {t : ℝ}

open Qatlib.Concepts.SchattenDiamond.DiamondNorm

variable [Fintype W] [DecidableEq W]

/-- A finite two-sided estimate. The upper bound is exact, applies to
each table independently, and permits every nonnegative physical time.
The lower bound uses one hard table at time one and allows diamond
error 1/(128m). It places no prior bound on the workspace. -/
def Matching (n : ℕ) (s : Table n → Fin (2^n) → SignCube W) : Prop :=
  (∀ (f : Table n) (t : ℝ) (ht : 0 ≤ t),
    Within (W:=W) n ((input (s f)).spec.flow t ht)) ∧
  ∃ f : Table n, ∀ (A : Type) [Fintype A] [DecidableEq A]
    (g : ℕ) (u : Program W A g),
    finiteDiamondNorm ((realize u).map - (input (s f)).spec.flow 1 zero_le_one) ≤
      ENNReal.ofReal (accuracy n) → 2^n ≤ 548*(n+1)*g

private theorem lower (h : 2^n ≤ (548+66*n)*g) : 2^n ≤ 548*(n+1)*g :=
  h.trans (Nat.mul_le_mul_right _ (by omega))

/-- The worst-case ordinary two-body gate count on the m=2^n row
family is Θ(m/(1+log₂ m)). -/
theorem matching (n : ℕ) : Matching n family := by
  obtain ⟨f,hf⟩ := hard n
  exact ⟨fun f _ ht => table f ht,f,fun A _ _ g u h => lower (hf A g u h)⟩

/-- The same sharp order for m=2^(2k) rows when the number of rows
is at most the square of the number of system qubits. -/
theorem padded_matching (k : ℕ) :
    2^(2*k) ≤ GateBound.width k ^ 2 ∧ Matching (2*k) paddedFamily := by
  obtain ⟨f,hf⟩ := padded_hard k
  exact ⟨polynomial_rows k,fun f _ ht => padded f ht,f,fun A _ _ g u h => lower (hf A g u h)⟩

end Qatlib.Papers.LindbladSim16.MainResults.TableSplit
