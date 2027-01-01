/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LayerGeometry
public import Qatlib.Papers.QImagTime19.MainResults.LayerRadius
public import Qatlib.Papers.QImagTime19.MainResults.LocalReadout

@[expose] public section

/-!
# Local QITE on a layered sequence of neighborhoods

For the target of Equation (38), the support need not grow with the
number of terms in a layer. The depth bound concerns the neighborhoods
of the selected radius, not merely the original Hamiltonian terms.
Without a depth guarantee, the global construction in LocalAccuracy
continues to apply.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LayeredEvolution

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

variable {N d m : ℕ} [NeZero m] {p : Fin N ↪ (Fin d → ℤ)}
    {S : Fin m → Finset (Fin N)} {H : Fin m → Matrix (Bits N) (Bits N) ℂ}
    {ψ : State (Bits N)} {C τ v ε : ℝ} {L k b D s : ℕ}

/-- Physical support and simultaneous accuracy at a supplied radius.
The scalar bound is explicit in the depth and original diameter. -/
theorem at_radius (hC : 0 < C) (hψ : ‖ψ‖ = 1)
    (hs : ∀ i, Supported (S i) (H i)) (hne : ∀ i, (S i).Nonempty)
    (hk : ∀ i, (S i).card ≤ k) (hd : ∀ i, Diameter p (S i) D)
    (hH : ∀ i, ‖H i‖ ≤ 1) (ht : |τ| ≤ 1 / 2) (hv : 0 ≤ v)
    (hc : ∀ t < L, Clustering p C (trotterSeq H τ ψ t))
    {level : ℕ → ℕ} (hl : Layered (gates p S v) L b level)
    (he : factor C v * (↑(s * (2 * (b * (D + 2 * ⌊v⌋₊)) + 1) ^ d : ℕ) *
      (b * mass C d)) ≤ ε) :
    let U := LocalReadout.controller p S v H τ ψ
    (∀ t < L, LocalUnitary (splitSites (gates p S v t)) (U t) ∧
      U t ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
      (gates p S v t).card ≤ min N (k * (2 * ⌊v⌋₊ + 1) ^ d)) ∧
    ∀ connected, MarginalsWithin connected (trotterSeq H τ ψ L) (qiteSeq U ψ L) s ε := by
  have hb (x : Fin N) : visits (fun t => S (index m t)) L x ≤ b :=
    visit_bound hl (fun _ _ => subset_neighborhood p _ hv) x
  intro U
  obtain ⟨hu,herr⟩ := LocalReadout.trace_bounds hC hψ hs hne hH ht hv hc hb
  refine ⟨?_,?_⟩
  · intro t ht'
    refine ⟨(hu t ht').1,(hu t ht').2,le_min ?_ ?_⟩
    · simpa using Finset.card_le_univ (gates p S v t)
    · exact (neighborhood_card _ _ _).trans (Nat.mul_le_mul_right _ (hk _))
  · intro connected R _ hr
    have hsize := (volume hl (p := p) (fun t _ => diameter_ball (hd (index m t)) v) R).trans
      (Nat.mul_le_mul_right _ hr)
    exact (herr R).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hsize) (mul_nonneg (Nat.cast_nonneg _) (mass_pos _ hC).le))
      (factor_pos _ _).le).trans he)

/-- With a certified layer budget on the enlarged supports, neither the
radius nor the operation sizes require the total number of terms m. -/
theorem local_error {n : ℕ} {β : ℝ}
    (hC : 0 < C) (hψ : ‖ψ‖ = 1) (hs : ∀ i, Supported (S i) (H i))
    (hne : ∀ i, (S i).Nonempty) (hk : ∀ i, (S i).card ≤ k) (hd : ∀ i, Diameter p (S i) D)
    (hH : ∀ i, ‖H i‖ ≤ 1) (hn : 0 < n) (hβ : 0 ≤ β) (ht : 2 * β ≤ n) (hε : 0 < ε)
    (hc : ∀ t < n * m, Clustering p C (trotterSeq H (β / n) ψ t))
    {level : ℕ → ℕ}
    (hl : Layered (gates p S (LayerRadius.radius C b D d s ε)) (n*m) b level) :
    let v := LayerRadius.radius C b D d s ε
    let U := LocalReadout.controller p S v H (β / n) ψ
    (∀ t < n*m, LocalUnitary (splitSites (gates p S v t)) (U t) ∧
      U t ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
      (gates p S v t).card ≤ min N (k * (2 * ⌊v⌋₊ + 1) ^ d)) ∧
    ∀ connected, MarginalsWithin connected
      (trotterSeq H (β / n) ψ (n*m)) (qiteSeq U ψ (n*m)) s ε := by
  have hτ : |β / (n : ℝ)| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : (0 : ℝ) < n)]
    linarith
  exact at_radius hC hψ hs hne hk hd hH hτ (LayerRadius.nonneg hC) hc hl
    (LayerRadius.budget hC hε b D d s)

end Qatlib.Papers.QImagTime19.MainResults.LayeredEvolution
