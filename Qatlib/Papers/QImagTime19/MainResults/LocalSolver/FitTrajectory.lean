/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.PauliStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Fitted Pauli pulses along a QITE trajectory

Use a real normal solution at each ideal Trotter input. Run the
resulting exponential pulses on their own approximate output states.
In addition to the localization error of Eqs. (32)–(34) the quadratic
error per fit gives a separate contribution proportional to `mβ²/n`,
with an explicit dependence on the largest domain dimension.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.LocalSolver

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults.LocalSupport
open Qatlib.Papers.QImagTime19.MainResults.FilterScale
open Qatlib.Papers.QImagTime19.MainResults.LocalFilter
open scoped ComplexOrder
open LatticeSupport Resource.PauliTable RealFit CorrelationStep
open LatticeEvolution (index radius propagate)
open Qatlib.Foundations.PureStateMath (HamiltonianEvolution hamiltonianEvolution_unitary)

namespace PauliFit

variable {N m n d k : ℕ}

/-- Sequence of actual joint-register gates obtained by exponentiating
the local Hermitian matrices of a real coefficient table. -/
def schedule (T : ℕ → Finset (Fin N)) (τ : ℝ) (b : ∀ s, Label (T s) → ℝ) :
    ℕ → Matrix (Bits N) (Bits N) ℂ :=
  fun s => lift (splitSites (T s))
    (HamiltonianEvolution (FitDirection.generator (test (T s)) (b s)) τ)

variable [NeZero m] {p : Fin N ↪ (Fin d → ℤ)} {S : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)} {C β v ε : ℝ}

omit [NeZero m] in
private theorem size_bound (p : Fin N ↪ (Fin d → ℤ)) (v : ℝ) {T : Finset (Fin N)}
    (hk : T.card ≤ k) :
    (neighborhood p T v).card ≤ min N (k * (2 * ⌊v⌋₊ + 1)^d) := by
  refine le_min ?_ ((neighborhood_card _ _ _).trans (Nat.mul_le_mul_right _ hk))
  simpa using Finset.card_le_univ (neighborhood p T v)

omit [NeZero m] in
/-- The extracted matrix is Hermitian without a support assumption. -/
theorem term_hermitian (T : Finset (Fin N)) {G : Matrix (Bits N) (Bits N) ℂ}
    (h : G.IsHermitian) : (localTerm T G).IsHermitian :=
  h.submatrix (fun i => (splitSites T).symm (fun _ => false, i))

omit [NeZero m] in
/-- Compression to the selected coordinates preserves the term norm bound. -/
theorem term_bound (T : Finset (Fin N)) {G : Matrix (Bits N) (Bits N) ℂ}
    (h : ‖G‖ ≤ 1) : ‖localTerm T G‖ ≤ 1 :=
  (block_norm (splitSites T) (fun _ => false) G).trans h

omit [NeZero m] in
private theorem step_size (hβ : 0 ≤ β) (hn : 0 < n) (ht : 2*β ≤ n) :
    |β / (n:ℝ)| ≤ 1/2 := by
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : (0:ℝ) < n)]
  linarith

/-- Full run from real normal solutions with a bounded generator norm.
The accuracy statement tracks the local dimension for each gate and
uses a common physical upper bound for the final accumulation. -/
theorem trajectory (rule : FitRule)
    (hs : ∀ i, Supported (S i) (H i)) (hk : ∀ i, (S i).card ≤ k)
    (hh : ∀ i, (H i).IsHermitian) (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hβ : 0 ≤ β) (hn : 0 < n) (ht : 2*β ≤ n) (hv : 0 ≤ v)
    (hc : ∀ s < n*m, Clustering p C (trotterSeq H (β/n) ψ s))
    (b : ∀ s, Label (regions p S v s) → ℝ)
    (hb : ∀ s < n*m,
      let T := regions p S v s
      let G := localTerm T (H (index m s))
      let φ := trotterSeq H (β/n) ψ s
      system (family T) φ *ᵥ b s = rhs (family T) φ (target T rule G (β/n) φ) ∧
      ‖FitDirection.generator (test T) (b s)‖ ≤ Real.sqrt ((2:ℝ)^T.card) * Real.exp 1) :
    let T := regions p S v
    let U := schedule T (β/n) b
    let Φ := trotterSeq H (β/n) ψ
    let δ := 2 * Real.sqrt 2 * Real.exp (-v / (2*C))
    let q := min N (k * (2 * ⌊v⌋₊ + 1)^d)
    (∀ s < n*m, LocalUnitary (splitSites (T s)) (U s) ∧
      U s ∈ Matrix.unitaryGroup (Bits N) ℂ ∧ (T s).card ≤ q ∧ ActsOnAtMost q (U s) ∧
      ‖Φ (s+1) - act (U s) (Φ s)‖ ≤ δ + rule.rate (2 ^ (T s).card) * (β/n)^2) ∧
    ‖Φ (n*m) - qiteSeq U ψ (n*m)‖ ≤ (n*m : ℕ) * δ +
      m * β^2 / n * rule.rate (2^q) := by
  intro T U Φ δ q
  have hτ := step_size hβ hn ht
  have hup (s : ℕ) (hs' : s < n*m) : LocalUnitary (splitSites (T s)) (U s) ∧
      U s ∈ Matrix.unitaryGroup (Bits N) ℂ ∧ (T s).card ≤ q ∧ ActsOnAtMost q (U s) ∧
      ‖Φ (s+1) - act (U s) (Φ s)‖ ≤ δ + rule.rate (2 ^ (T s).card) * (β/n)^2 := by
    let i := index m s
    have hnψ := trotterSeq_norm_eq_one H (β/n) hψ s
    have h := step (T s) rule hnψ (term_hermitian (T s) (hh i)) (term_bound (T s) (hH i))
      hβ hn ht (hb s hs').1 (hb s hs').2
    dsimp only at h
    have hr : lift (splitSites (T s)) (localTerm (T s) (H i)) = H i :=
      recover (hs i) (subset_neighborhood p (S i) hv)
    rw [hr] at h
    have hg := LocalSolver.step hnψ (hc s hs') (hs i) (hH i) hτ hv
    have hq : (T s).card ≤ q := size_bound p v (hk i)
    exact ⟨h.2.1, h.2.2.1, hq, sites_budget (T s) h.2.1 hq,
      h.2.2.2.trans (add_le_add_left hg.2.2 _)⟩
  refine ⟨hup, ?_⟩
  refine accumulated_error_le (n*m) (δ + rule.rate (2^q) * (β/n)^2) _
    (Ψ := qiteSeq U ψ) (Φ := Φ) rfl ?_ ?_
  · intro s hsl
    rw [qiteSeq]
    obtain ⟨-, hu, hq, -, he⟩ := hup s hsl
    refine propagate hu _ (he.trans (add_le_add_right ?_ _))
    exact mul_le_mul_of_nonneg_right (rule.rate_mono (Nat.pow_le_pow_right (by decide) hq))
      (sq_nonneg _)
  · apply le_of_eq
    push_cast
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

end PauliFit

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
