/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.DenseFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sine-squared law on the actual graph at the common rate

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

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Simultaneous controls for the centered operator, all rooted powers
and the diagonal drift on the uniform input. -/
def Tested (p : unitInterval) (G : SimpleGraph V) :=
  Typical p (depth (Fintype.card V)) G ∧
    ‖drift p G‖ ≤ ρ (Fintype.card V) * spread (Fintype.card V) p

/-- These deterministic tests hold on an event of probability tending to one. -/
theorem HighDegree.tested {f : ℕ → unitInterval} (h : HighDegree f) :
    Whp f (fun n G => Tested (f n) G) := by
  simpa only [Tested,Fintype.card_fin] using h.typical.both h.drift

/-- Explicit finite error on the entire observed probability. -/
def curveError (n : ℕ) (p : unitInterval) (t : ℝ) :=
  2*(3*spread n p+2*t*(3*ρ n*spread n p+(spread n p)^2)+ρ n)

/-- The physical curve at the author's fixed jumping rate. The
probability error holds for every mark and every nonnegative time. -/
theorem Tested.graph_curve (h : Tested p G) (hk : 0 < depth (Fintype.card V))
    (hd : 0 < scale (Fintype.card V) p) (i : V) (ht : 0 ≤ t) :
    |hit G i (1/scale (Fintype.card V) p) t -
      Real.sin (t/Real.sqrt (Fintype.card V))^2| ≤ curveError (Fintype.card V) p t := by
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
  rw [frame_hit G i hd]
  exact sine_curve (pair_hermitian (perturb_hermitian _ _) _ _) ht h₀ h₁
    (trial_close he hu) (trial_close he hv) hu hv
    (by rw [hx,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp])

/-- A time interval of length T√n has an error involving the squared
spectral width, rather than the width itself multiplied by √n. -/
def windowError (n : ℕ) (p : unitInterval) (T : ℝ) :=
  2*(3*spread n p + 2*T*(3*spread n p + Real.sqrt n*(spread n p)^2)+ρ n)

/-- The finite bound is uniform in the elapsed time on each prescribed
square-root window. -/
theorem curve_window (hn : 0 < n) (p : unitInterval) (ht : t ≤ a*Real.sqrt n) :
    curveError n p t ≤ windowError n p a := by
  have hs := spread_nonneg n p
  have hp := (rho_pos hn).le
  have he : Real.sqrt n * ρ n = 1 := mul_inv_cancel₀ (by positivity)
  have hx := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ 3*ρ n*spread n p+(spread n p)^2 by positivity)
  unfold curveError windowError
  linarith [congrArg (fun x => a*spread n p*x) he]

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
