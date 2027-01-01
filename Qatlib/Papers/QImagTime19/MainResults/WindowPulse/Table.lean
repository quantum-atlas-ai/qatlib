/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowPulse.Controlled

@[expose] public section

/-!
# Polar gates from dyadically accurate tables for all local observations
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

/-- The same sequence works simultaneously for all sets of at most s sites.
The bound on each supplied readout is independent of the total number of terms. -/
theorem table_error (hC : 0 < C) (hε : 0 < ε) (hψ : ‖ψ‖ = 1)
    (hs : ∀ i, Supported (F i) (H i)) (hne : ∀ i, (F i).Nonempty)
    (hd : ∀ i, Diameter p (F i) w)
    (hH : ∀ i, ‖H i‖ ≤ 1) (ht : |τ| ≤ 1 / 2)
    (hc : ∀ t < n*m, Clustering p C (trotterSeq H τ ψ t))
    (hr : v = reach C n k r d w s ε)
    {level : ℕ → ℕ} (hl : Layered (gates p F v) (n*m) (n * colors k r d v) level)
    (ρ : LocalSolver.Table (gates p F v))
    (hρ : ∀ t < n*m, traceDist (ρ t)
      (marginal (gates p F v t) (trotterSeq H τ ψ t)) ≤ 1 / 2 ^ bits (v / (4*C))) :
    let T := gates p F v
    let U := LocalSolver.gates T (LocalSolver.terms T H) τ ρ
    ∀ connected, MarginalsWithin connected (trotterSeq H τ ψ (n*m)) (qiteSeq U ψ (n*m)) s ε := by
  intro T U
  have hv : 4*C ≤ v := by rw [hr]; exact le_max_left _ _
  refine controlled hC hε hψ hs hne hd hH ht hc hr hl ?_
  intro t h
  have hu := LocalSolver.noisy_step (trotterSeq_norm_eq_one H τ hψ t) (hc t h)
    (hs (index m t)) (hH _) ht ((show 0 ≤ 4*C by positivity).trans hv) (hρ t h)
  exact ⟨hu.1, hu.2.1, hu.2.2.trans (step_budget hC hv)⟩

end Qatlib.Papers.QImagTime19.MainResults.WindowPulse
