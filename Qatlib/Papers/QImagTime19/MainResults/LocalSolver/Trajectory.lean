/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.DomainInput
public import Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution

@[expose] public section

/-!
# Local input tables and a fixed sequence of QITE gates

The gate list for Eqs. (26)–(35) of arXiv:1901.07653v3 uses one
domain Hamiltonian and one domain density matrix per step. Given
the exact marginal of each *ideal* Trotter state, the resulting
unitaries can be run on their own approximate states. The theorem
does not assume those two trajectories have equal local readouts.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter

open LatticeSupport CorrelationStep
open LatticeEvolution (index radius propagate)

variable {N d m : ℕ}

/-- One operator on each region, allowing the number of sites to vary
as the Trotter terms cycle. -/
abbrev Table (T : ℕ → Finset (Fin N)) :=
  ∀ s, Matrix (T s → Bool) (T s → Bool) ℂ

/-- Fixed sequence of full-register unitaries from local matrices only.
Each step consults just the corresponding row in the two tables. -/
def gates (T : ℕ → Finset (Fin N)) (A : Table T) (τ : ℝ) (ρ : Table T) :
    ℕ → Matrix (Bits N) (Bits N) ℂ :=
  fun s => update (T s) (A s) τ (ρ s)

/-- Local input records of any given state history. -/
def readouts (T : ℕ → Finset (Fin N)) (ψ : ℕ → State (Bits N)) : Table T :=
  fun s => marginal (T s) (ψ s)

variable [NeZero m]

/-- Physical neighborhoods, in the order in which the Trotter factors act. -/
def regions (p : Fin N ↪ (Fin d → ℤ)) (S : Fin m → Finset (Fin N)) (v : ℝ) :
    ℕ → Finset (Fin N) :=
  fun s => neighborhood p (S (index m s)) v

/-- Extract the local Hamiltonian of each factor on its own region. -/
def terms (T : ℕ → Finset (Fin N)) (H : Fin m → Matrix (Bits N) (Bits N) ℂ) : Table T :=
  fun s => localTerm (T s) (H (index m s))

variable {p : Fin N ↪ (Fin d → ℤ)} {S : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)} {C τ v : ℝ}

/-- The domain-data rule realizes the local action and prefix estimates
for every step of the normalized Trotter experiment. -/
theorem trajectory (L : ℕ) (hs : ∀ i, Supported (S i) (H i)) (hH : ∀ i, ‖H i‖ ≤ 1)
    (hψ : ‖ψ‖ = 1) (ht : |τ| ≤ 1 / 2) (hv : 0 ≤ v)
    (hc : ∀ s < L, Clustering p C (trotterSeq H τ ψ s)) :
    let T := regions p S v
    let A := terms T H
    let ρ := readouts T (trotterSeq H τ ψ)
    let U := gates T A τ ρ
    let δ := 2 * Real.sqrt 2 * Real.exp (-v / (2*C))
    (∀ s < L, LocalUnitary (splitSites (T s)) (U s) ∧
      U s ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
      ‖trotterSeq H τ ψ (s+1) - act (U s) (trotterSeq H τ ψ s)‖ ≤ δ) ∧
    ∀ s ≤ L, ‖trotterSeq H τ ψ s - qiteSeq U ψ s‖ ≤ s*δ := by
  intro T A ρ U δ
  have hu (s : ℕ) (h : s < L) : LocalUnitary (splitSites (T s)) (U s) ∧
      U s ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
      ‖trotterSeq H τ ψ (s+1) - act (U s) (trotterSeq H τ ψ s)‖ ≤ δ :=
    step (trotterSeq_norm_eq_one H τ hψ s) (hc s h) (hs (index m s)) (hH _) ht hv
  refine ⟨hu, fun s hsl => ?_⟩
  refine accumulated_error_le s δ _ (Ψ := qiteSeq U ψ) (Φ := trotterSeq H τ ψ) rfl ?_ le_rfl
  intro j hj
  rw [qiteSeq]
  exact propagate (hu j (hj.trans_le hsl)).2.1 _ (hu j (hj.trans_le hsl)).2.2

/-- At the prescribed radius the selected gates satisfy the final
accuracy and the actual physical qubit budget of the lattice model. -/
theorem global_error {k n : ℕ} {β ε : ℝ}
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hC : 0 < C) (hn : 0 < n) (hβ : 0 ≤ β) (ht : 2 * β ≤ n) (hε : 0 < ε)
    (hc : ∀ s < n * m, Clustering p C (trotterSeq H (β/n) ψ s)) :
    let v := radius C n m ε
    let T := regions p S v
    let Φ := trotterSeq H (β/n) ψ
    let U := gates T (terms T H) (β/n) (readouts T Φ)
    (∀ s < n*m, LocalUnitary (splitSites (T s)) (U s) ∧
       U s ∈ Matrix.unitaryGroup (Bits N) ℂ ∧
       (T s).card ≤ min N (k * (2 * ⌊v⌋₊ + 1) ^ d) ∧
       ActsOnAtMost (min N (k * (2 * ⌊v⌋₊ + 1) ^ d)) (U s)) ∧
    ‖Φ (n*m) - qiteSeq U ψ (n*m)‖ ≤ ε := by
  intro v T Φ U
  have ht' : |β / (n:ℝ)| ≤ 1/2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : (0:ℝ) < n)]
    linarith
  obtain ⟨hu, he⟩ := trajectory (n*m) hs hH hψ ht' (show 0 ≤ v from le_max_left _ _) hc
  refine ⟨?_, (he _ le_rfl).trans (LatticeEvolution.budget hC hn hε)⟩
  intro s hsl
  obtain ⟨hl, hunit, _⟩ := hu s hsl
  have hb : (T s).card ≤ min N (k * (2 * ⌊v⌋₊ + 1)^d) := by
    refine le_min ?_ ((neighborhood_card _ _ _).trans (Nat.mul_le_mul_right _ (hk _)))
    simpa using Finset.card_le_univ (T s)
  exact ⟨hl, hunit, hb, sites_budget (T s) hl hb⟩

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
