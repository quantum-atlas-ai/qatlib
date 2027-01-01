/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ProdFormSpec21.MainResults.Spectral.OffGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reading the true and effective phases on the same measured bin
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.ProdFormSpec21.MainResults.Spectral

open Matrix Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ P Q U V W A B H X Y : Matrix ι ι ℂ}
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
variable {xs ys : List (Matrix (Fin D) (Fin D) ℂ)}
open Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.AmplitudeCore.PhaseEstimation
open Qatlib.Papers.QAlgorithms97.MainResults.PhaseEstimation
open Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Concepts.SpectralFilter.PhaseReadout


/-- Circular distance to a perturbed phase controls circular
distance to the original phase, even at a wrap. The input
angles are in radians and both distances are in turns. -/
theorem readout_transfer (a x y : ℝ) :
    bhmt11CircleDist a (turns y) ≤ bhmt11CircleDist a (turns x) + |y-x|/(2*Real.pi) := by
  let k := round (turns x-a)
  let d := ⌊y/(2*Real.pi)⌋ - ⌊x/(2*Real.pi)⌋ - k
  have he : (d:ℝ)+turns y-a = turns x-a-(k:ℝ)+(y-x)/(2*Real.pi) := by
    unfold d turns
    rw [Int.fract,Int.fract]
    push_cast
    ring
  refine (bhmt_phase_estimation_theorem11_distance_le _ _ d).trans ?_
  rw [he,bhmt_phase_estimation_theorem11_distance_round]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi)]

/-- The off-grid output of the actual repeated product has
a nearest bin for the matched phase. The same bin estimates
the true phase within half a bin plus the angular bias. -/
theorem repeated_readout {p : Fin D → ℝ} (hm : 2 < m) (ht : 0 < t)
    (hr : productStep δ xs ^ L = HamiltonianEvolution F t)
    (he : Energies F f p) (v : EuclideanSpace ℂ (Fin D))
    (hb : t*|p j-E| < ε) (ho : 1-ε/(25*t) ≤ ‖⟪f j,v⟫_ℂ‖^2) :
    ∃ a : Fin m,
      bhmt11CircleDist ((a.val:ℝ)/m) (turns (-t*p j)) ≤ 1/(2*(m:ℝ)) ∧
      bhmt11CircleDist ((a.val:ℝ)/m) (turns (-t*E)) < 1/(2*(m:ℝ))+ε/(2*Real.pi) ∧
      (1-ε/(25*t))*(4/Real.pi^2) ≤
        MarginalProbLeft (qpeOutput m (productStep δ xs ^ L) v.ofLp) {a} := by
  obtain ⟨a,ha,hp⟩ := nearest_output he t v hm j
  rw [hr]
  refine ⟨a,ha,?_,(mul_le_mul_of_nonneg_right ho (by positivity)).trans hp⟩
  have hh : |-t*E - -t*p j| = t*|p j-E| := by
    rw [← mul_sub,abs_mul,abs_neg,abs_of_pos ht,abs_sub_comm]
  exact (readout_transfer _ (-t*p j) _).trans_lt (add_lt_add_of_le_of_lt ha
    (div_lt_div_of_pos_right (hh.trans_lt hb) (by positivity)))

end Qatlib.Papers.ProdFormSpec21.MainResults.Spectral
