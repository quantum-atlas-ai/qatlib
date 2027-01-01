/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.RoundedPairedReadout
public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.PhaseUnitary
public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.State

@[expose] public section

/-!
# Unitary preparations and the two phase gates of [BihamEtAl2001], §II
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Word

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Matrix
open Qatlib.Foundations.MatrixAlgebra.PhaseUnitary

variable {I M L : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [Fintype L] [DecidableEq L]

/-- The unit complex phase in the convention of Eqs. (2.1) and (2.3). -/
def phase (u : ℝ) : ℂ := Complex.exp (Complex.I * (u : ℂ))

/-- The modulus is one even at the zero and full-turn endpoints. -/
theorem phase_norm (u : ℝ) : ‖phase u‖ = 1 := by
  rw [phase, mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The reference state is the indicated column of the supplied unitary. -/
theorem column (A : Matrix I I ℂ) (j i : I) :
    ApplyGate A (Ket j) i = A i j := by
  simp [ApplyGate, Matrix.mulVec, dotProduct, Ket]

/-- Every normalized initial distribution of complex amplitudes admits a
preparation from the chosen input label. This prices a single supplied unitary. -/
theorem prepare (j : I) (a : QState I) (ha : Normalized a) :
    ∃ B : Matrix I I ℂ, B ∈ unitaryGroup I ℂ ∧ ApplyGate B (Ket j) = a := by
  let W : Matrix I (Fin 1) ℂ := Matrix.of fun i _ => a i
  have hw : Wᴴ * W = 1 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_left (Subsingleton.elim u v)]
    calc
      _ = ((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
        rfl
      _ = 1 := by rw [show ∑ i, ‖a i‖ ^ 2 = 1 from ha, Complex.ofReal_one]
  obtain ⟨B,_,hb,h⟩ :=
    Qatlib.Foundations.MatrixGeometry.State.exists_unitary_extend_cols W
      (fun _ => j) (fun _ _ _ => Subsingleton.elim _ _) hw
  exact ⟨B, by rwa [mem_unitaryGroup_iff,star_eq_conjTranspose],
    funext fun i => (column B j i).trans (h i 0)⟩

/-- The source phase oracle is legal for any angle and any partition. -/
theorem phase_query (γ : ℝ) :
    generalizedPhaseQuery (M := M) (U := L) γ ∈ unitaryGroup (StateIndex M L) ℂ := by
  apply diagonal_unitary
  intro i
  cases i with
  | inl j => exact phase_norm γ
  | inr j => exact norm_one

/-- The global minus sign in Eq. (2.2) is included in the reference gate. -/
def zeroPhase (s : I) (β : ℝ) : Matrix I I ℂ :=
  Matrix.diagonal fun i => if i = s then -phase β else -1

/-- The signed phase about a single basis vector is a unitary gate. -/
theorem zero_unitary (s : I) (β : ℝ) : zeroPhase s β ∈ unitaryGroup I ℂ := by
  apply diagonal_unitary
  intro i
  split <;> simp [phase_norm]

end Qatlib.Papers.RecurGrover00.MainResults.Word
