/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.EnergyCluster
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Scaling the occupation and spectral window estimates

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
namespace Common

variable {V : Type} [Fintype V] [DecidableEq V] {i j k : V} {n m : ℕ}
variable {H A B : Matrix V V ℂ} {x y z s w u v : EuclideanSpace ℂ V}
variable {a b c d t r p q T C K L M R ε δ η σ Δ : ℝ}
open intervalIntegral
variable {E f : V → ℝ} {S D : Finset V}
variable {Y : V → EuclideanSpace ℂ V}

/-- Order-independent parameters for the common-input obstruction.
The terminal time is bounded by C M, the successful amplitudes by
ε from below, and the fraction of successful sites by a from below. -/
structure Budget (C ε a d p r b : ℝ) : Prop where
  /-- Positive time constant. -/
  clock : 0 < C
  /-- Positive amplitude threshold. -/
  amplitude : 0 < ε
  /-- Positive fraction of the graph. -/
  fraction : 0 < a
  /-- Free-occupation coefficient. -/
  source : 0 < d
  /-- Scale for the integral inequality. -/
  scale : 0 < p
  /-- Minimum mass of a short interval. -/
  mass : 0 < r
  /-- Minimum fraction in the common energy cluster. -/
  cluster : 0 < b
  /-- Threshold for retaining half of a successful set. -/
  trim : 2*(C+1) ≤ d*a
  /-- Each of the first two contributions uses at most one quarter
  of the comparison budget. -/
  time : p^2*d+C*r ≤ p*ε/4
  /-- The cluster is small enough for the Gram argument. -/
  gram : 20*b < a/2*(ε/16*r)^4

/-- Parameters can be fixed before choosing the graph, driver or
input. In particular none depends on the rate. -/
theorem budgets (hc : 0 < C) (he : 0 < ε) (ha : 0 < a) :
    ∃ d p r b, Budget C ε a d p r b := by
  let d := 2*(C+1)/a
  let p := ε/(8*d)
  let r := p*ε/(8*C)
  have hd : 0 < d := by unfold d; positivity
  have hp : 0 < p := by unfold p; positivity
  have hr : 0 < r := by unfold r; positivity
  refine ⟨d,p,r,a*(ε/16*r)^4/64,hc,he,ha,hd,hp,hr,by positivity,?_,?_,?_⟩
  · exact le_of_eq (by unfold d; field_simp)
  · have hl : p*d = ε/8 := by unfold p; field_simp
    have hu : C*r = p*ε/8 := by unfold r; field_simp
    exact le_of_eq (by linarith [congrArg (fun x => p*x) hl])
  linarith [show 0 < a*(ε/16*r)^4 by positivity]

variable {ySize : ℝ}

/-- The scaled scalar inequality at any admissible stopping time. -/
theorem Budget.allowance (h : Budget C ε a d p r b) (hm : 0 < M) (ht : T ≤ C*M)
    (hs : 0 < σ) (hu : 8 ≤ p*ε*σ*M) :
    (p*M)^2*(d/M) + (T*r+2/σ) ≤ 2*(p*M)*(ε/4) := by
  have he : (p*M)^2*(d/M) = M*(p^2*d) := by field_simp
  have hv : 2/σ ≤ M*(p*ε/4) := (div_le_iff₀ hs).mpr (by linarith)
  rw [he]
  linarith [mul_le_mul_of_nonneg_left h.time hm.le,mul_le_mul_of_nonneg_right ht h.mass.le]

/-- The residual and separation scales are respectively much smaller
and much larger than their comparison thresholds. -/
theorem Budget.room (h : Budget C ε a d p r b) (hm : 0 < M) (hd : 0 < Δ)
    (hs : 0 ≤ σ) (hu : σ ≤ b*Δ) (hv : 1 ≤ b*Δ*M)
    (hl : a*M^2 ≤ 2*ySize) (hh : ySize ≤ M^2) :
    4*(b*M^2*Δ+ySize*(2*σ)+2*M) < Δ*ySize*(ε/16*r)^4 := by
  have hf := mul_lt_mul_of_pos_right h.gram (show 0 < M^2*Δ by positivity)
  have hg := mul_le_mul_of_nonneg_right hl (show 0 ≤ Δ*(ε/16*r)^4 by positivity)
  have hk := mul_le_mul_of_nonneg_right hh hs
  linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg M),mul_le_mul_of_nonneg_right hv hm.le]

end Common

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
