/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.MeshData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Accumulation of the corrected local errors in the ordered sweep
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
variable {Y₀ P₁ R₁ : ℕ → Matrix (Fin D) (Fin D) ℂ} {b₀ : ℕ → ℂ}


/-- Executed right-endpoint product of the phase-step
matrices. The earliest pulse acts first. -/
def sweep (Y : ℕ → Matrix (Fin D) (Fin D) ℂ) : ℕ → Matrix (Fin D) (Fin D) ℂ
  | 0 => 1
  | n+1 => Y (n+1)*sweep Y n

/-- Each partial physical sweep remains unitary. -/
theorem sweep_unitary (h : ∀ k ≤ n, Y₀ k ∈ unitaryGroup (Fin D) ℂ) :
    sweep Y₀ n ∈ unitaryGroup (Fin D) ℂ := by
  induction n with
  | zero => exact Submonoid.one_mem _
  | succ n ih =>
    rw [sweep]
    exact Submonoid.mul_mem _ (h _ le_rfl) (ih (fun k hk => h k (by omega)))

/-- The projector corrected by the most recent edge.
The initial point uses the same correction as the first
right endpoint. -/
def frame (Y P R : ℕ → Matrix (Fin D) (Fin D) ℂ) (n : ℕ) :=
  P n + edgeCorrection Y P R (n-1)

/-- The correction changes every point by at most one
endpoint term. -/
theorem MeshData.frame_close (h : MeshData Y₀ P₁ R₁ b₀ M g α)
    (hm : 0 < M) (hg : 0 < g) (hn : n ≤ M) :
    ‖frame Y₀ P₁ R₁ n - P₁ n‖ ≤ 8*α/g := by
  rw [frame,add_sub_cancel_left]
  exact h.correction hg (by omega)

/-- Each actual right-endpoint gate intertwines the
corrected frames up to a second-order remainder. -/
theorem MeshData.local_transport (h : MeshData Y₀ P₁ R₁ b₀ M g α)
    (hg : 0 < g) (hg' : g ≤ 1) (hn : n+1 ≤ M) :
    ‖frame Y₀ P₁ R₁ (n+1)*Y₀ (n+1) - Y₀ (n+1)*frame Y₀ P₁ R₁ n‖ ≤
      432*α^2/g := by
  have hc : ‖edgeCorrection Y₀ P₁ R₁ n - edgeCorrection Y₀ P₁ R₁ (n-1)‖ ≤ 384*α^2/g := by
    cases n with
    | zero => rw [Nat.zero_sub,sub_self,norm_zero]; positivity
    | succ n => exact h.variation hg hg' hn
  exact (h.1 _ hn).defect_bound (h.1 n (by omega)).2.1 hg hg' (h.edge hg hn).1 hc

/-- Intertwining along an actual ordered product costs
only the sum of the local remainders. -/
theorem MeshData.frame_transport (h : MeshData Y₀ P₁ R₁ b₀ M g α)
    (hg : 0 < g) (hg' : g ≤ 1) (hn : n ≤ M) :
    ‖frame Y₀ P₁ R₁ n*sweep Y₀ n - sweep Y₀ n*frame Y₀ P₁ R₁ 0‖ ≤
      n*(432*α^2/g) := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    have hu := (h.1 _ hn).1
    have hv : sweep Y₀ n ∈ unitaryGroup (Fin D) ℂ :=
      sweep_unitary (fun k hk => (h.1 k (by omega)).1)
    rw [sweep]
    exact (transport_add hu hv (h.local_transport hg hg' hn) (ih (by omega))).trans_eq
      (by push_cast;ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
