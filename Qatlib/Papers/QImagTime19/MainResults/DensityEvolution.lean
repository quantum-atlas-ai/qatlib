/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.DensityRadius
public import Qatlib.Papers.QImagTime19.MainResults.LayeredEvolution

@[expose] public section

/-!
# A local QITE guarantee independent of the number of terms

For the approximation target of arXiv:1901.07653v3, Equation (38),
assume bounded term geometry and a bound on the number of terms
per site. Order a round using only supports and scalar data, repeat
it n times, and require Equation (24) on that ordered ideal trajectory.
This avoids an implicit assumption on the depth of enlarged supports.
Reordering changes a finite Trotter product in general.

The radius depends on the term cardinality, diameter, incidence,
correlation length, dimension, number of rounds, region size and
tolerance. It has no dependence on the total term or site count.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.DensityEvolution

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LatticeSupport
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep
open Qatlib.Papers.QImagTime19.MainResults.LatticeKernel
open Qatlib.Papers.QImagTime19.MainResults.ReadoutStep
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution
open Qatlib.Papers.QImagTime19.MainResults.ReadoutCone
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring

variable {N d m : ℕ} [NeZero m] {p : Fin N ↪ (Fin d → ℤ)}
    {S : Fin m → Finset (Fin N)} {C ε : ℝ} {n k r D : ℕ}

/-- Construct a common order before choosing the Hamiltonians, the
initial state or the test region. The correlation condition concerns
the resulting ideal sequence. The same gates meet the error target
for all connected regions of size at most s, in any connectivity. -/
theorem local_error (s : ℕ) (hn : 0 < n) (hC : 0 < C) (hε : 0 < ε)
    (hne : ∀ i, (S i).Nonempty) (hk : ∀ i, (S i).card ≤ k)
    (hd : ∀ i, Diameter p (S i) D) (hr : Incidence S r) :
    let v := DensityRadius.radius C n k r d D s ε
    ∃ π : Equiv.Perm (Fin m),
      ∀ H : Fin m → Matrix (Bits N) (Bits N) ℂ, (∀ i, Supported (S i) (H i)) →
      (∀ i, ‖H i‖ ≤ 1) → ∀ ψ : State (Bits N), ‖ψ‖ = 1 →
      ∀ β : ℝ, 0 ≤ β → 2 * β ≤ n →
      (∀ t < n*m, Clustering p C (trotterSeq (H ∘ π) (β / n) ψ t)) →
      let U := LocalReadout.controller p (S ∘ π) v (H ∘ π) (β / n) ψ
      (∀ t < n*m, LocalUnitary (splitSites (gates p (S ∘ π) v t)) (U t) ∧
        U t ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
        (gates p (S ∘ π) v t).card ≤ min N (k * (2 * ⌊v⌋₊ + 1) ^ d)) ∧
      ∀ connected, MarginalsWithin connected
        (trotterSeq (H ∘ π) (β / n) ψ (n*m)) (qiteSeq U ψ (n*m)) s ε := by
  intro v
  obtain ⟨π,level,hl⟩ := order p v hr hk n
  refine ⟨π,?_⟩
  intro H hs hH ψ hψ β hβ ht hc
  have hτ : |β / (n : ℝ)| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : (0 : ℝ) < n)]
    linarith
  exact LayeredEvolution.at_radius hC hψ (fun i => hs (π i)) (fun i => hne (π i))
    (fun i => hk (π i)) (fun i => hd (π i)) (fun i => hH (π i)) hτ
    (DensityRadius.nonneg hC) hc hl (DensityRadius.budget hC hε n k r d D s)

end Qatlib.Papers.QImagTime19.MainResults.DensityEvolution
