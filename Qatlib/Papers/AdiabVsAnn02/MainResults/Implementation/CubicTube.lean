/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicApprox
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A joint analytic neighborhood of a bounded family of tilted rows

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

variable {J : Set ℝ} {L M R ζ : ℝ}

private abbrev Inputs := ℝ × ℝ × ℝ × ℝ × ℝ

private def stencil (q : ℕ) (t a b : ℝ) (p : Inputs × ℝ) :=
  rowAt q t a b p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2

private theorem increment_smooth (hw : Wing q t a b) (p : Inputs) (hx : p.1 ∈ lane a b)
    (σ : ℝ) : ContDiffAt ℝ ω (fun y : Inputs × ℝ =>
      increment q t a b y.1.2.1 y.1.2.2.1 σ y.1.1) (p,0) := by
  have hd : ContDiffAt ℝ ω (deriv (pitch q t a b)) p.1 := (hw.pitch_analytic hx).deriv.contDiffAt
  have h₀ : ContDiffAt ℝ ω (transport q t a b 0) p.1 := (hw.transport_analytic hx 0).contDiffAt
  have h₁ : ContDiffAt ℝ ω (transport q t a b 1) p.1 := (hw.transport_analytic hx 1).contDiffAt
  have hz : ContDiffAt ℝ ω (fun y : Inputs × ℝ => y.1.1) (p,(0:ℝ)) := by fun_prop
  have hk : ContDiffAt ℝ ω (fun y : Inputs × ℝ => y.1.2.1) (p,(0:ℝ)) := by fun_prop
  have ht : ContDiffAt ℝ ω (fun y : Inputs × ℝ => y.1.2.2.1) (p,(0:ℝ)) := by fun_prop
  unfold increment slopeAt mix
  exact ((hd.comp (f := fun y : Inputs × ℝ => y.1.1) (p,(0:ℝ)) hz).neg.div_const _).add
    ((contDiffAt_const (c := σ)).mul (((((contDiffAt_const (c := (1:ℝ))).sub hk).mul
      (h₀.comp (f := fun y : Inputs × ℝ => y.1.1) (p,(0:ℝ)) hz)).add (hk.mul (h₁.comp (f := fun y : Inputs × ℝ => y.1.1) (p,(0:ℝ)) hz))).add ht))

private theorem stencil_analytic (hw : Wing q t a b) (p : Inputs) (hx : p.1 ∈ lane a b) :
    AnalyticAt ℝ (stencil q t a b) (p,0) := by
  have hr : p.1*(1-p.1) ≠ 0 := (mul_pos hx.1.1 (sub_pos.mpr hx.1.2)).ne'
  have hp : ContDiffAt ℝ ω (fun y : Inputs × ℝ => pitch q t a b y.1.1) (p,(0:ℝ)) :=
    (hw.pitch_analytic hx).contDiffAt.comp (f := fun y : Inputs × ℝ => y.1.1) (p,(0:ℝ)) (by fun_prop : ContDiffAt ℝ ω
      (fun y : Inputs × ℝ => y.1.1) (p,(0:ℝ)))
  have h₁ := increment_smooth hw p hx 1
  have h₂ := increment_smooth hw p hx (-1)
  apply ContDiffAt.analyticAt
  unfold stencil rowAt ratioAt forward backward middle fieldAt costShift gSym
  fun_prop (disch := simpa using hr)

/-- The constant works simultaneously for all grid points of the interval,
all bounded detunings and tilts, and all exponents with bounded defects. -/
theorem Wing.stencil_error (hw : Wing q t a b) (hJ : Zone a b J) (M L : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x ∈ J, ∀ κ : ℝ, |κ| ≤ M →
      ∀ ζ : ℝ, |ζ| ≤ 1 → ∀ u : ℝ, |u| ≤ L → ∀ v : ℝ, |v| ≤ L →
      ∀ h : ℝ, |h| ≤ δ →
        |rowAt q t a b x κ ζ u v h-bottom q t-h*tiltShift q t a b κ ζ x| ≤ C*h^2 := by
  have h₁ := isCompact_Icc (a := -M) (b := M)
  have h₂ := isCompact_Icc (a := (-1:ℝ)) (b := 1)
  have h₃ := isCompact_Icc (a := -L) (b := L)
  have hc := hJ.compact.prod (h₁.prod (h₂.prod (h₃.prod h₃)))
  obtain ⟨δ,C,hδ,hC,he⟩ := uniform_first (stencil q t a b) hc
    (fun p hp => stencil_analytic hw p (hJ.inside hp.1))
  refine ⟨δ,C,hδ,hC,?_⟩
  intro x hx κ hk ζ hz u hu v hv h hh
  rw [← hw.row_zero (hJ.inside hx) κ ζ u v]
  exact he (x,κ,ζ,u,v) ⟨hx,abs_le.mp hk,abs_le.mp hz,abs_le.mp hu,abs_le.mp hv⟩
    h hh _ (hw.row_derivative (hJ.inside hx) κ ζ u v)

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
