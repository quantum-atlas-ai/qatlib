/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.CellBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Prefix control of the two ordered evolutions in the interaction picture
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


/-- A product of n nearly trivial unitaries stays within nδ of the identity. -/
theorem sweep_distance {Y₀ : ℕ → Matrix (Fin D) (Fin D) ℂ}
    (h : ∀ j ≤ n, Y₀ j ∈ unitaryGroup (Fin D) ℂ ∧ ‖Y₀ j-1‖ ≤ δ) :
    ‖sweep Y₀ n-1‖ ≤ n*δ := by
  induction n with
  | zero => simp [sweep]
  | succ n ih =>
    rw [sweep]
    exact (append_distance (h _ le_rfl).1 _).trans
      ((add_le_add (h _ le_rfl).2 (ih fun j hj => h j (by omega))).trans_eq (by push_cast;ring))

/-- On a grid prefix the exact product stays within the full physical time
of the identity, uniformly in the sample count. -/
theorem ideal_prefix (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1) (hδ : 0 ≤ δ) (hm : 0 < M) (hn : n ≤ M) :
    ‖sweep (exactStep F G δ M) n-1‖ ≤ M*δ := by
  refine (sweep_distance ?_).trans (mul_le_mul_of_nonneg_right
    (show (n:ℝ) ≤ M by exact_mod_cast hn) hδ)
  intro j hj
  obtain ⟨hs,hs'⟩ := sample_interval hm (hj.trans hn)
  exact ⟨hamiltonianEvolution_unitary (drive_hermitian hf hg _) _,
    (cell_distances hf hg ha hb hδ hs hs').1⟩

/-- The same prefix estimate for the product of actual pulse pairs. -/
theorem split_prefix (hf : F.IsHermitian) (hg : G.IsHermitian)
    (ha : ‖F‖ ≤ 1) (hb : ‖G‖ ≤ 1) (hδ : 0 ≤ δ) (hm : 0 < M) (hn : n ≤ M) :
    ‖sweep (splitStep F G δ M) n-1‖ ≤ M*δ := by
  refine (sweep_distance ?_).trans (mul_le_mul_of_nonneg_right
    (show (n:ℝ) ≤ M by exact_mod_cast hn) hδ)
  intro j hj
  obtain ⟨hs,hs'⟩ := sample_interval hm (hj.trans hn)
  exact ⟨pulse_unitary hf hg _ _,(cell_distances hf hg ha hb hδ hs hs').2⟩

/-- A single defect in the interaction picture differs from the
uncorrected defect by at most twice the prefix bound times its norm. -/
theorem sandwich_difference (hv : V ∈ unitaryGroup (Fin D) ℂ)
    (ha : ‖U-1‖ ≤ t) (hb : ‖V-1‖ ≤ t) (hx : ‖X‖ ≤ x) :
    ‖Uᴴ*X*V-X‖ ≤ 2*t*x := by
  have hu : ‖Uᴴ-1‖ ≤ t := by
    rw [← show (1 : Matrix (Fin D) (Fin D) ℂ)ᴴ = 1 from conjTranspose_one,
      ← conjTranspose_sub,← star_eq_conjTranspose,norm_star]
    exact ha
  have he : Uᴴ*X*V-X = (Uᴴ-1)*X*V + X*(V-1) := by
    rw [sub_mul,one_mul,sub_mul,mul_sub,mul_one]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_mem_unitary _ hv]
  have ht := (norm_nonneg _).trans ha
  have hx' := (norm_nonneg _).trans hx
  exact (add_le_add ((norm_mul_le _ _).trans (mul_le_mul hu hx (norm_nonneg _) ht))
    ((norm_mul_le _ _).trans (mul_le_mul hx hb (norm_nonneg _) hx'))).trans_eq (by ring)

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
