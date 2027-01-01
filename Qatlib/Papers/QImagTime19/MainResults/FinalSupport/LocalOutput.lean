/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.TerminalBudget
public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Schedule

@[expose] public section

/-!
# A term-count independent width for the terminal local QITE condition

Take Eq. (24) for all disjoint domains, including disconnected ones,
at the terminal pure state. Distinct lattice sites have distance at
least one. Starting from the product input of Eq. (23), the original
ordered slots suffice for the simultaneous output guarantee in Eq. (38).
Only the final slot may add a block of sites to its term support.

This is a qualitative width bound. The larger block can be spatially
dispersed. No approximation of intermediate states, efficient access to
terminal data or particular value of the printed Eq. (37) is asserted.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

open CorrelationStep LatticeEvolution

variable {N d n m k L : ℕ} [NeZero m]
    {p : Fin N ↪ (Fin d → ℤ)} {S : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)} {C τ ε : ℝ}

/-- The same sequence of gates simultaneously handles every readout.
No permutation of the factors, bound on term incidence or condition on
the diameter of the terms is needed. Any number r of slots at least m
suffices, including one full pass even for a longer target product. -/
theorem ordered_output {r : ℕ} (s : ℕ) (hL : m ≤ r) (hC : 0 < C) (hε : 0 < ε)
    (hs : ∀ i, Supported (S i) (H i)) (hψ : ‖ψ‖ = 1) (hp : ProductClustering.Product ψ)
    (hc : Clustering p C (trotterSeq H τ ψ L)) :
    ∃ (B : Finset (Fin N)) (U : ℕ → Matrix (Bits N) (Bits N) ℂ),
      B.card ≤ blockBudget d C s ε ∧
      (∀ t, LocalUnitary (splitSites (slot S B r t)) (U t)) ∧
      ∀ connected, MarginalsWithin connected (trotterSeq H τ ψ L) (qiteSeq U ψ r) s ε := by
  obtain ⟨u,hu,hu₀⟩ := normalized hψ hp
  obtain ⟨B,b,a,χ,hb,ha,ho,hχ,hx,he⟩ := clustered_terminal s hC hε
    (trotterSeq_norm_eq_one H τ hψ L) hc hu (outside hψ hu hu₀ hs τ L)
  obtain ⟨U,hU,hr⟩ := ordered hL hu hu₀ ha ho hχ hx
  exact ⟨B,U,hb,hU,hr.symm ▸ he⟩

/-- Width depends on the locality k, lattice dimension d, clustering
length C, readout size s and tolerance ε only. The guarantee holds for
all readouts of that size, including all connected regions in Eq. (38). -/
theorem local_output (s : ℕ) (hn : 0 < n) (hC : 0 < C) (hε : 0 < ε)
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hψ : ‖ψ‖ = 1) (hp : ProductClustering.Product ψ)
    (hc : Clustering p C (trotterSeq H τ ψ (n*m))) :
    let q := blockBudget d C s ε + k
    ∃ U : ℕ → Matrix (Bits N) (Bits N) ℂ,
      (∀ t < n*m, U t ∈ Matrix.unitaryGroup (Bits N) ℂ ∧ ActsOnAtMost (min N q) (U t)) ∧
      ∀ connected, MarginalsWithin connected (trotterSeq H τ ψ (n*m)) (qiteSeq U ψ (n*m)) s ε := by
  intro q
  obtain ⟨B,U,hb,hu,he⟩ := ordered_output s (Nat.le_mul_of_pos_left m hn) hC hε hs hψ hp hc
  refine ⟨U,?_,he⟩
  intro t _
  refine ⟨SiteMove.global (hu t),sites_budget _ (hu t) (le_min ?_ ?_)⟩
  · simpa using Finset.card_le_univ (slot S B (n*m) t)
  · have hi := hk (index m t)
    unfold slot
    split
    · exact (Finset.card_union_le _ _).trans (by omega)
    · omega

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
