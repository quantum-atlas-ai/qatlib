/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowPulse.Radius
import Qatlib.Papers.QImagTime19.MainResults.MarginalTarget

@[expose] public section

/-!
# Simultaneous marginal error for pulses within the enlarged step budget
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.WindowPulse

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep (Clustering)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence colors)
open Qatlib.Papers.QImagTime19.MainResults.LayerGrowth (width)
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone
open Qatlib.Papers.QImagTime19.MainResults.ReadoutStep (factor factor_pos)
open Qatlib.Papers.QImagTime19.MainResults.LatticeKernel (mass mass_pos)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)

variable {N d m n k r w s b L : ℕ} {C v ε τ : ℝ}
  {p : Fin N ↪ (Fin d → ℤ)} {ψ : State (Bits N)}

variable [NeZero m] {F : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ}

/-- A pulse family implementing the prescribed one-step error is adequate on
every requested region. This interface also covers finite-precision gate selection. -/
theorem controlled (hC : 0 < C) (hε : 0 < ε) (hψ : ‖ψ‖ = 1)
    (hs : ∀ i, Supported (F i) (H i)) (hne : ∀ i, (F i).Nonempty)
    (hd : ∀ i, Diameter p (F i) w)
    (hH : ∀ i, ‖H i‖ ≤ 1) (ht : |τ| ≤ 1 / 2)
    (hc : ∀ t < n*m, Clustering p C (trotterSeq H τ ψ t))
    (hr : v = reach C n k r d w s ε)
    {level : ℕ → ℕ} (hl : Layered (gates p F v) (n*m) (n * colors k r d v) level)
    {U : ℕ → Matrix (Bits N) (Bits N) ℂ}
    (hu : ∀ t < n*m, LocalUnitary (splitSites (gates p F v t)) (U t) ∧
      U t ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
      ‖trotterSeq H τ ψ (t+1) - act (U t) (trotterSeq H τ ψ t)‖ ≤
        2 * Real.sqrt 2 * Real.exp (-v / (2*(2*C)))) :
    ∀ connected, MarginalsWithin connected (trotterSeq H τ ψ (n*m)) (qiteSeq U ψ (n*m)) s ε := by
  have hc' : 0 < 2*C := by positivity
  have hv : 0 ≤ v := (show 0 ≤ 4*C by positivity).trans (hr ▸ le_max_left _ _)
  let b := n * colors k r d v
  have hb (x : Fin N) : visits (fun t => F (index m t)) (n*m) x ≤ b :=
    visit_bound hl (fun _ _ => subset_neighborhood p _ hv) x
  intro connected R _ hsize
  by_cases hr' : R.Nonempty
  · rw [marginal_eq, marginal_eq]
    apply OutsideTest.test_bound
    intro A _ hh hn
    rw [Matrix.mul_sub, Matrix.trace_sub, FilterIdentity.test, FilterIdentity.test]
    have hcc (t : ℕ) (hlt : t < n*m) := doubled hC (hc t hlt)
    refine (telescope hc' hψ hs hne hH ht hv hcc hu hr' ⟨A,rfl⟩ hh hn).trans ?_
    have hvol := (volume hl (p := p) (fun t _ => diameter_ball (hd (index m t)) v) R).trans
      (Nat.mul_le_mul_right _ hsize)
    have hm := (total p hc' _ hb (cone (gates p F v) (n*m) R)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hvol)
        (mul_nonneg (Nat.cast_nonneg _) (mass_pos _ hc').le))
    refine (mul_le_mul_of_nonneg_left hm (factor_pos _ _).le).trans ?_
    unfold b
    rw [hr]
    exact reach_le hC hε n k r d w s
  · exact (MarginalTarget.dimension_one (trotterSeq_norm_eq_one H τ hψ (n*m))
      (LocalAccuracy.norm_prefix hψ (L := n*m) (U := U) (fun t h => (hu t h).2.1) _ le_rfl)
      _ _ ((splitSites R).trans (Equiv.prodComm _ _))
      (by simp [Finset.not_nonempty_iff_eq_empty.mp hr'])).trans hε.le

end Qatlib.Papers.QImagTime19.MainResults.WindowPulse
