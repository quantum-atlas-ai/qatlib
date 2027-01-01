/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.FeedbackTransport
public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.FeedbackBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Propagating QITE feedback errors at a rate set by physical time

An implementation need only approximate the optimal local action at
its visited states. This covers both gate selection from perturbed
readouts and real least-squares pulses. When only the ideal trajectory
clusters, near-identity transport replaces a fixed factor per step by
a factor that tends to one. The exponent tracks both the dimension of
the domains and the total time `mβ` of all terms.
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
open LatticeEvolution (index radius)

variable {N n m d k : ℕ} {C β v : ℝ}

private theorem accumulate {e : ℕ → ℝ} {b a : ℝ} (heb : e 0 = 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 ≤ β) (hn : 0 < n)
    (h : ∀ s < n*m, e (s+1) ≤ Real.exp (a*|β/n|) * e s + b) :
    e (n*m) ≤ ((n*m:ℕ):ℝ) * b * Real.exp (a * β * m) := by
  let t := a * |β/n|
  have hp : 0 ≤ t := mul_nonneg ha (abs_nonneg _)
  have hstep (s : ℕ) (hs : s ≤ n*m) : e s ≤ s * b * Real.exp (s * t) := by
    induction s with
    | zero => simp [heb]
    | succ s ih =>
      have he := h s hs
      have hi := ih (Nat.le_of_succ_le hs)
      refine he.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le) b).trans ?_)
      have hz : b ≤ b * Real.exp (((s:ℝ)+1) * t) :=
        le_mul_of_one_le_right hb (Real.one_le_exp (by positivity))
      rw [Nat.cast_succ, add_mul _ 1 b, one_mul, add_mul (_*b)]
      refine add_le_add ?_ hz
      rw [mul_left_comm, ← Real.exp_add, add_mul, one_mul, add_comm t]
  have he : ((n*m:ℕ):ℝ) * t = a * β * m := by
    rw [Nat.cast_mul, show t = a * (β/n) from by
      dsimp only [t]; rw [abs_of_nonneg (by positivity)]]
    field_simp
  simpa only [he] using hstep (n*m) le_rfl

/-- A uniform number of sites for all neighborhoods of k-site terms.
The dimension of such a region is at most `2^q`. -/
theorem regions_size [NeZero m] {S : Fin m → Finset (Fin N)}
    (p : Fin N ↪ (Fin d → ℤ)) (v : ℝ) (hk : ∀ i, (S i).card ≤ k) (s : ℕ) :
    (regions p S v s).card ≤ min N (k * (2 * ⌊v⌋₊ + 1)^d) := by
  refine le_min ?_ ((neighborhood_card _ _ _).trans (Nat.mul_le_mul_right _ (hk _)))
  simpa using Finset.card_le_univ (regions p S v s)

private theorem gate_comparison {p : Fin N ↪ (Fin d → ℤ)}
    {S : Finset (Fin N)} {H : Matrix (Bits N) (Bits N) ℂ}
    {x y : State (Bits N)} {τ : ℝ} {q : ℕ}
    (hs : Supported S H) (hH : ‖H‖ ≤ 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ht : |τ| ≤ 1/2) (hv : 0 ≤ v) (hq : (neighborhood p S v).card ≤ q) :
    let T := neighborhood p S v
    let F := imaginaryStep H τ
    let G := fun z => act (update T (localTerm T H) τ (marginal T z)) z
    let δ := 2 * Real.sqrt 2 * Real.exp (-v / (2*C))
    (Clustering p C x → ‖F x - F y‖ + ‖F y - G y‖ ≤
      Real.exp (feedbackExponent (2^q) * |τ|) * ‖x-y‖ + 8 * δ) ∧
    (Clustering p C y → ‖F x - F y‖ + ‖F y - G y‖ ≤ Real.exp (2*|τ|) * ‖x-y‖ + δ) := by
  intro T F G δ
  constructor
  · intro hc
    have hr : lift (splitSites T) (localTerm T H) = H := recover hs (subset_neighborhood p S hv)
    have h := transport_optimum (splitSites T) (A := localTerm T H) (by rwa [hr]) ht hx hy
    dsimp only at h
    rw [hr, domain_density, domain_density] at h
    have hn : Fintype.card (T → Bool) ≤ 2^q := by
      simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using!
        Nat.pow_le_pow_right (n := 2) (by decide) hq
    have hδ := (LocalSolver.step hx hc hs hH ht hv).2.2
    refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hδ (by norm_num)))
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (feedbackExponent_mono hn) (abs_nonneg _)))
      (norm_nonneg _)
  · intro hc
    exact add_le_add (filter_stability hH τ hx hy) (LocalSolver.step hy hc hs hH ht hv).2.2

variable [NeZero m] {p : Fin N ↪ (Fin d → ℤ)} {S : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)}

/-- Feedback estimate from a uniform excess error `κ` relative to the
local optimizer at each actual input. The first conclusion uses only
ideal clustering. The second uses clustering on the visited states. -/
theorem propagate_feedback {κ : ℝ} (hs : ∀ i, Supported (S i) (H i))
    (hk : ∀ i, (S i).card ≤ k) (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hβ : 0 ≤ β) (hn : 0 < n) (ht : 2*β ≤ n) (hv : 0 ≤ v) (hκ : 0 ≤ κ)
    (Y : ℕ → State (Bits N)) (h₀ : Y 0 = ψ) (hy : ∀ s, ‖Y s‖ = 1)
    (he : ∀ s < n*m,
      let T := regions p S v s
      let G := localTerm T (H (index m s))
      let z := imaginaryStep (H (index m s)) (β/n) (Y s)
      ‖z - Y (s+1)‖ ≤ ‖z - act (update T G (β/n) (marginal T (Y s))) (Y s)‖ + κ) :
    let Φ := trotterSeq H (β/n) ψ
    let δ := 2 * Real.sqrt 2 * Real.exp (-v / (2*C))
    let q := min N (k * (2 * ⌊v⌋₊ + 1)^d)
    ((∀ s < n*m, Clustering p C (Φ s)) →
      ‖Φ (n*m) - Y (n*m)‖ ≤ ((n*m:ℕ):ℝ) * (8*δ + κ) *
        Real.exp (feedbackExponent (2^q) * β * m)) ∧
    ((∀ s < n*m, Clustering p C (Y s)) →
      ‖Φ (n*m) - Y (n*m)‖ ≤ ((n*m:ℕ):ℝ) * (δ + κ) * Real.exp (2 * β * m)) := by
  intro Φ δ q
  let err := fun s => ‖Φ s - Y s‖
  have hstart : err 0 = 0 := by simp [err, Φ, trotterSeq, h₀]
  have hτ : |β / (n:ℝ)| ≤ 1/2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : (0:ℝ) < n)]
    linarith
  have hstep (s : ℕ) (hs' : s < n*m) :
      (Clustering p C (Φ s) → err (s+1) ≤
        Real.exp (feedbackExponent (2^q) * |β/n|) * err s + (8*δ + κ)) ∧
      (Clustering p C (Y s) → err (s+1) ≤ Real.exp (2*|β/n|) * err s + (δ + κ)) := by
    let i := index m s
    have h := gate_comparison (C := C) (hs i) (hH i) (trotterSeq_norm_eq_one H (β/n) hψ s)
      (hy s) hτ hv (regions_size p v hk s)
    have htri := norm_sub_le_norm_sub_add_norm_sub (Φ (s+1))
      (imaginaryStep (H i) (β/n) (Y s)) (Y (s+1))
    have hsum := htri.trans (add_le_add_right (he s hs') _)
    rw [← add_assoc] at hsum
    exact ⟨fun hc => hsum.trans (by rw [← add_assoc]; exact add_le_add_left (h.1 hc) κ),
      fun hc => hsum.trans (by rw [← add_assoc]; exact add_le_add_left (h.2 hc) κ)⟩
  have hd : 0 ≤ δ := by dsimp only [δ]; positivity
  exact ⟨fun hc => accumulate hstart (by unfold feedbackExponent; positivity)
    (by positivity) hβ hn (fun s h => (hstep s h).1 (hc s h)),
    fun hc => accumulate hstart (by norm_num) (by positivity) hβ hn
      (fun s h => (hstep s h).2 (hc s h))⟩

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
