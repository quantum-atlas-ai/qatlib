/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.SpinGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite qubit example still satisfies Proposition 1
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
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- The analog and split sample generators at the same ordered rank
have a common gap, at every mesh size and every permitted time. -/
theorem spin_mesh (hz : pauliZ.IsHermitian) (hx : pauliX.IsHermitian)
    (ht : 0 < t) (h' : t ≤ 1/256) (hm : 0 < M) (hg : gap ≤ 1/2) (i : Fin 2) :
    DriveGap hz hx M i gap ∧ SplitGap hz hx (by positivity : 0 < t/M) M i gap := by
  have hh : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hδ : 0 < t/M := by positivity
  have hd := (div_le_self ht.le hh).trans h'
  constructor
  · exact fun n _ j hj k hk => le_trans (show gap ≤ 1 by linarith only [hg])
      (spin_gap hz hx i (sampleAt M n) j hj k hk)
  intro n hn
  obtain ⟨hs,hs'⟩ := sample_interval hm hn
  exact spin_effective_gap hδ hd hs hs' (sample_effective hz hx hδ M n) i hg

/-- No conflict with (35). The qubit example has a nonzero
inverse-linear error and still satisfies the full two-term
estimate of Proposition 1 with the same gap and duration. -/
theorem spin_two_terms (ht : 0 < t) (h' : t ≤ 1/256)
    (hm : 2 ≤ M) (hl : 0 < gap) (hg : gap ≤ 1/2) (i : Fin 2) :
    t^2/(16*M) ≤ spinError t M i ∧
      spinError t M i ≤ 249600*twoTermBound ‖pauliZ-pauliX‖ ‖pfComm pauliZ pauliX‖ M gap t := by
  have hz : pauliZ.IsHermitian := pauliZ_conjTranspose
  have hx : pauliX.IsHermitian := pauliX_conjTranspose
  have hm' : 0 < M := by omega
  obtain ⟨hd,he⟩ := spin_mesh hz hx ht h' hm' hg i
  have hh : gap ≤ ‖pauliZ-pauliX‖ := by linarith only [hg,spin_distance.1]
  exact ⟨(spin_bounds ht h' hm i).1,
    proposition_one hz hx hm' ht hl hh (spin_cutoff ht h' hm') hd he⟩

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
