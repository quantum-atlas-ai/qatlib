/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.Interaction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Noncancelling signed expansion of the two propagated products
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {t s x y h δ ε gap E : ℝ} {m n k L : ℕ}
open Qatlib.Concepts.TrotterFormula.LieStrang PhaseCircuit
variable {D : ℕ} {a b : ℂ}
variable {F G R S : Matrix (Fin D) (Fin D) ℂ}
variable {i j : Fin D} {J K : Finset (Fin D)}
variable {e f : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))}
variable {v w z : EuclideanSpace ℂ (Fin D)}
variable {d r : Fin D → ℂ} {u : Fin D → ℝ}
variable {layers : Fin m → Matrix (Fin D) (Fin D) ℂ}
open scoped InnerProductSpace
variable {A B H X Y Z U V W P Q V₀ R₀ P₀ : Matrix (Fin D) (Fin D) ℂ}
variable {M : ℕ} {g g₀ q α β γ : ℝ}
open Qatlib.Foundations.OperatorErrors.OperatorError


/-- The full signed commutator expansion, with the error linear in
prefix length once M and the single-pulse duration are fixed. -/
theorem relative_expansion (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1) (hδ : 0 ≤ δ) (hm : 0 < M) (hn : n ≤ M) :
    ‖relativeSweep F G δ M n - 1 + sweepWeight δ M n • pfComm F G‖ ≤
      n*(8*M*δ^3) := by
  induction n with
  | zero => simp [relativeSweep,sweep,sweepWeight_zero]
  | succ n ih =>
    have he : relativeSweep F G δ M (n+1) - 1 + sweepWeight δ M (n+1) • pfComm F G =
        relativeSweep F G δ M n - 1 + sweepWeight δ M n • pfComm F G +
          (relativeSweep F G δ M (n+1) - relativeSweep F G δ M n +
            cellWeight δ (sampleAt M (n+1)) • pfComm F G) := by
      rw [sweepWeight_next δ hm,add_smul]
      abel
    rw [he]
    exact (norm_add_le _ _).trans
      ((add_le_add (ih (by omega)) (increment_error hf hg ha hb hδ hm hn)).trans_eq
        (by push_cast;ring))

/-- The same expansion at actual duration T, for the two complete
unitary products. The bound is uniform in every grid size M>0. -/
theorem sweep_expansion (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1) (ht : 0 ≤ t) (hm : 0 < M) :
    ‖(idealSweep F G t M)ᴴ * splitSweep F G t M - 1 +
      sweepWeight (t/M) M M • pfComm F G‖ ≤ 8*t^3/M := by
  refine (relative_expansion hf hg ha hb (by positivity : 0 ≤ t/M) hm le_rfl).trans_eq ?_
  have : (M:ℝ) ≠ 0 := by positivity
  field_simp

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
