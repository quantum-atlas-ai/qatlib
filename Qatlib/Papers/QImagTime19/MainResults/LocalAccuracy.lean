/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.MarginalControl

@[expose] public section

/-!
# Simultaneous local accuracy for QITE

Taking half the target tolerance for the vector error gives one
sequence that works on every specified physical subsystem in Equation
(38) of arXiv:1901.07653v3. This general construction retains a
dependence on the total number of terms. In particular, it makes no
assumption about the order or the spatial density of the filters.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalAccuracy

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open Qatlib.Papers.QImagTime19.MainResults.LatticeSupport
open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution

/-- A finite interval of unitary steps suffices for normalized readout. -/
theorem norm_prefix {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {U : ℕ → Matrix ι ι ℂ} {ψ : State ι} (hψ : ‖ψ‖ = 1)
    {L : ℕ} (hU : ∀ s < L, U s ∈ Matrix.unitaryGroup ι ℂ) (r : ℕ) (hr : r ≤ L) :
    ‖qiteSeq U ψ r‖ = 1 := by
  induction r with
  | zero => exact hψ
  | succ s ih =>
    rw [qiteSeq, norm_act_unitary (hU s hr), ih (by omega)]

variable {N d m : ℕ} [NeZero m] {p : Fin N ↪ (Fin d → ℤ)}
    {S : Fin m → Finset (Fin N)} {H : Fin m → Matrix (Bits N) (Bits N) ℂ}
    {ψ : State (Bits N)} {C β ε : ℝ}

/-- Accuracy for every connected region and every size limit, with
one choice of gates and the integer volume bound for the lattice. -/
theorem all_regions {k n : ℕ}
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hC : 0 < C) (hn : 0 < n) (hβ : 0 ≤ β) (ht : 2 * β ≤ n) (hε : 0 < ε)
    (hc : ∀ s < n * m, Clustering p C (trotterSeq H (β / n) ψ s)) :
    let v := radius C n m (ε / 2)
    ∃ U : ℕ → Matrix (Bits N) (Bits N) ℂ,
      (∀ s < n * m,
        let T := neighborhood p (S (index m s)) v
        LocalUnitary (splitSites T) (U s) ∧ U s ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
        T.card ≤ min N (k * (2 * ⌊v⌋₊ + 1) ^ d)) ∧
      ∀ (connected : Finset (Fin N) → Prop) (size : ℕ),
        MarginalsWithin connected (trotterSeq H (β / n) ψ (n*m)) (qiteSeq U ψ (n*m)) size ε := by
  intro v
  obtain ⟨U,hu,he⟩ := global_error hs hk hH hψ hC hn hβ ht (half_pos hε) hc
  refine ⟨U,fun s h => ⟨(hu s h).1,(hu s h).2.1,(hu s h).2.2.1⟩,?_⟩
  intro connected size
  exact MarginalControl.simultaneous connected size (trotterSeq_norm_eq_one H _ hψ _)
    (norm_prefix hψ (L := n*m) (fun s h => (hu s h).2.1) _ le_rfl) he

end Qatlib.Papers.QImagTime19.MainResults.LocalAccuracy
