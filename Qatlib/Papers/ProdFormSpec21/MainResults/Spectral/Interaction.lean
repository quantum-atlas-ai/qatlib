/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.PrefixBound
public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.MeshWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local interaction-picture increment along the digital adiabatic sweep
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


/-- Relative unitary of the interaction picture at sample n, using the
same right endpoints and total sample count for both evolutions. -/
def relativeSweep (F G : Matrix (Fin D) (Fin D) ℂ) (δ : ℝ) (M n : ℕ) :=
  (sweep (exactStep F G δ M) n)ᴴ * sweep (splitStep F G δ M) n

/-- One actual increment of the relative unitary is the single-cell
defect with an unsplit and a split prefix on opposite sides. -/
theorem relative_increment (hf : F.IsHermitian) (hg : G.IsHermitian)
    (δ : ℝ) (M n : ℕ) :
    relativeSweep F G δ M (n+1) - relativeSweep F G δ M n =
      (sweep (exactStep F G δ M) (n+1))ᴴ *
        (splitStep F G δ M (n+1)-exactStep F G δ M (n+1)) *
          sweep (splitStep F G δ M) n := by
  let A := exactStep F G δ M (n+1)
  have hu : A ∈ unitaryGroup (Fin D) ℂ :=
    hamiltonianEvolution_unitary (drive_hermitian hf hg _) _
  have hi : Aᴴ*A = 1 := mem_unitaryGroup_iff'.mp hu
  unfold relativeSweep
  rw [sweep,sweep,conjTranspose_mul,
    mul_sub,sub_mul,Matrix.mul_assoc _ (exactStep F G δ M (n+1))ᴴ (exactStep F G δ M (n+1)),
    hi,mul_one,Matrix.mul_assoc _ (splitStep F G δ M (n+1))]

/-- The interaction-picture defect retains the signed leading term
with uniform error at most 8Mδ³. -/
theorem increment_error (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1) (hδ : 0 ≤ δ) (hm : 0 < M) (hn : n+1 ≤ M) :
    ‖relativeSweep F G δ M (n+1) - relativeSweep F G δ M n +
      cellWeight δ (sampleAt M (n+1)) • pfComm F G‖ ≤ 8*M*δ^3 := by
  obtain ⟨hs,hs'⟩ := sample_interval hm hn
  let X := splitStep F G δ M (n+1)-exactStep F G δ M (n+1)
  have hx : ‖X‖ ≤ δ^2 := cell_error hf hg ha hb δ hs hs'
  have hu := ideal_prefix hf hg ha hb hδ hm hn
  have hv := split_prefix hf hg ha hb hδ hm (show n ≤ M by omega)
  have hw : sweep (splitStep F G δ M) n ∈ unitaryGroup (Fin D) ℂ :=
    sweep_unitary fun _ _ => pulse_unitary hf hg _ _
  have hh := sandwich_difference hw hu hv hx
  rw [← relative_increment hf hg] at hh
  let Y := relativeSweep F G δ M (n+1) - relativeSweep F G δ M n
  let Z := cellWeight δ (sampleAt M (n+1)) • pfComm F G
  have hr : ‖X+Z‖ ≤ 6*δ^3 := signed_cell_error hf hg ha hb hδ hs hs'
  have he : Y + Z = Y-X + (X+Z) := by abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add hh hr).trans ?_)
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ δ^3)]

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
