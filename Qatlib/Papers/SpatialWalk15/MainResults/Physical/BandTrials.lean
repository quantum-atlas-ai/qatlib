/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SignedPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Trial vectors controlling the two low modes of the actual walk

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {n k r m : ℕ} {p : unitInterval}
variable {H A B : Matrix V V ℂ} {M : Matrix V V ℝ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d t ε δ η σ : ℝ}

/-- A normalized target vector approximated by a sufficiently accurate
trial state. -/
def Quasimode (H : Matrix V V ℂ) (v : EuclideanSpace ℂ V) (a b η : ℝ) :=
  ‖v‖ = 1 ∧ ∃ x, ‖x-v‖ ≤ b ∧ ‖op (shifted H a) x‖ ≤ η

/-- With a sufficiently small error the trial detects a true level. -/
theorem Quasimode.detect [Nonempty V] (h : Quasimode H v a b η)
    (hh : H.IsHermitian) (hb : b ≤ 1/2) :
    ∃ i, |hh.eigenvalues i-a| ≤ 2*η := by
  obtain ⟨hu,x,hx,he⟩ := h
  have hv := (abs_norm_sub_norm_le _ _).trans hx
  rw [hu,abs_le] at hv
  exact find_level hh (by linarith [hv.1]) he

/-- Error in the displayed vectors. -/
def trialDistance (n : ℕ) (p : unitInterval) := 2*spread n p+2*ρ n

/-- Residual in units of the level scale 1/√n. -/
def relativeResidual (n : ℕ) (p : unitInterval) :=
  2*(3*spread n p + Real.sqrt n*spread n p^2)

/-- The dimensionless residual converts exactly to the allowance in
the signed combinations. -/
theorem residual_units (hn : 0 < n) (p : unitInterval) :
    relativeResidual n p * ρ n = 2*(3*ρ n*spread n p+spread n p^2) := by
  have hu : Real.sqrt n * ρ n = 1 := mul_inv_cancel₀ (by positivity)
  unfold relativeResidual
  linarith [congrArg (fun x => spread n p^2*x) hu]

/-- The signed targets in equation (3) have explicit trial vectors
at the two opposite energies in the centered frame. -/
theorem Tested.modes {G : SimpleGraph V} (h : Tested p G)
    (hk : 0 < depth (Fintype.card V)) (hd : 0 < scale (Fintype.card V) p)
    (ha : ρ (Fintype.card V) < 1) (i : V) (hσ : |σ| = 1) :
    Quasimode (pairFrame (perturb p G) (initial V) (ket i)) (printedState i σ)
      (-σ*ρ (Fintype.card V)) (trialDistance (Fintype.card V) p)
      (relativeResidual (Fintype.card V) p * ρ (Fintype.card V)) := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hu := initial_norm hn
  have hv := ket_norm i
  have he := h.1.normalized hk hd
  have hs := spread_nonneg (Fintype.card V) p
  have hp := (rho_pos hn).le
  have hx : ⟪ket i,initial V⟫_ℂ = (ρ (Fintype.card V):ℂ) := by rw [read_ket,initial_at]
  obtain ⟨hf,hg⟩ := h.1.cross hd hk i
  have h₀ := trial_bound he hs hu hv hp hx h.2 hf
  have h₁ := trial_bound he hs hv hu hp (initial_overlap i)
    (by rw [zero_self,norm_zero]; exact mul_nonneg hp hs) hg
  rw [pair_swap] at h₁
  rw [residual_units hn]
  refine ⟨printed_unit i ha hσ,_,?_,signed_residual h₁ h₀ hσ⟩
  have hy := (norm_sub_le_norm_sub_add_norm_sub (trial (perturb p G) (initial V))
    (initial V) (unmarked i)).trans
    (add_le_add (trial_close he hu) ((norm_sub_rev _ _).le.trans (unmarked_close i ha)))
  refine (signed_close (trial_close he hv) hy hσ).trans_eq ?_
  unfold trialDistance
  ring

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
