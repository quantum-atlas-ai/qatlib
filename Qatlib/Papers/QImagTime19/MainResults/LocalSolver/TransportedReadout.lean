/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.FeedbackPropagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Noisy QITE readouts under ideal-state clustering

Each reconstruction is compared with the marginal of the state actually
prepared. The transport estimate permits the clustering assumption to
remain on the ideal trajectory. The worst-case amplification depends
on the register size and the physical time, but no fixed number greater
than one is raised to the number of Trotter cycles.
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
variable [NeZero m] {p : Fin N ↪ (Fin d → ℤ)} {S : Fin m → Finset (Fin N)}
    {H : Fin m → Matrix (Bits N) (Bits N) ℂ} {ψ : State (Bits N)} {η ε : ℝ}

/-- Improved bound for the actual SVD feedback recursion. The matrix
returned at each step may be arbitrary, provided that its trace norm
error is at most `η` on the visited input. -/
theorem transported_readout (hs : ∀ i, Supported (S i) (H i))
    (hk : ∀ i, (S i).card ≤ k) (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1)
    (hβ : 0 ≤ β) (hn : 0 < n) (ht : 2*β ≤ n) (hv : 0 ≤ v)
    (hc : ∀ s < n*m, Clustering p C (trotterSeq H (β/n) ψ s))
    (read : Reconstruction (regions p S v)) :
    let T := regions p S v
    let Y := feedback T (terms T H) (β/n) ψ read
    let q := min N (k * (2 * ⌊v⌋₊ + 1)^d)
    let δ := 2 * Real.sqrt 2 * Real.exp (-v/(2*C))
    (∀ s < n*m, traceDist (read s (marginal (T s) (Y s))) (marginal (T s) (Y s)) ≤ η) →
    ‖trotterSeq H (β/n) ψ (n*m) - Y (n*m)‖ ≤
      ((n*m:ℕ):ℝ) * (8*δ + 2 * Real.sqrt (Real.exp 1 * η)) *
      Real.exp (feedbackExponent (2^q) * β * m) := by
  intro T Y q δ hr
  have hy (s : ℕ) : ‖Y s‖ = 1 := feedback_norm _ _ _ hψ read s
  have hτ : |β / (n:ℝ)| ≤ 1/2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity : (0:ℝ) < n)]
    linarith
  refine (propagate_feedback (p := p) (C := C) hs hk hH hψ hβ hn ht hv
    (by positivity : 0 ≤ 2 * Real.sqrt (Real.exp 1 * η)) Y rfl hy ?_).1 hc
  intro s hs'
  let G := localTerm (T s) (H (index m s))
  let ρ := marginal (T s) (Y s)
  have he : lift (splitSites (T s)) G = H (index m s) :=
    recover (hs _) (subset_neighborhood p _ hv)
  have h := excess (splitSites (T s)) (H := G) (by rw [he]; exact hH _)
    hτ (hy s) (ρ := read s ρ) (η := η) (by rw [domain_density]; exact hr s hs')
    (update_local (T s) G (β/n) ρ).1
  rw [he] at h
  exact h

/-- Conservative weight for dimension at most `2^N`. The factor eight
covers the localization loss under ideal-state clustering. -/
def transportWeight (N n m : ℕ) (β : ℝ) : ℝ :=
  8 * ((n*m:ℕ):ℝ) * Real.exp (feedbackExponent (2^N) * β * m)

theorem transportWeight_pos (N : ℕ) (β : ℝ) (hn : 0 < n) : 0 < transportWeight N n m β := by
  have hm := Nat.pos_of_neZero m
  unfold transportWeight
  positivity

/-- A complete radius and readout-precision choice for the actual
feedback process under ideal-state clustering. With fixed `N,m,β` the
weight grows linearly with `n`. The dimension factor can be very large. -/
theorem transported_target (hs : ∀ i, Supported (S i) (H i))
    (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1) (hC : 0 < C)
    (hβ : 0 ≤ β) (hn : 0 < n) (ht : 2*β ≤ n) (hε : 0 < ε)
    (hc : ∀ s < n*m, Clustering p C (trotterSeq H (β/n) ψ s))
    (read : Reconstruction (regions p S (feedbackRadius C (transportWeight N n m β) ε))) :
    let W := transportWeight N n m β
    let T := regions p S (feedbackRadius C W ε)
    let Y := feedback T (terms T H) (β/n) ψ read
    (∀ s < n*m, traceDist (read s (marginal (T s) (Y s))) (marginal (T s) (Y s)) ≤
      feedbackTolerance W ε) →
    ‖trotterSeq H (β/n) ψ (n*m) - Y (n*m)‖ ≤ ε := by
  intro W T Y hr
  let u := feedbackRadius C W ε
  let q := min N (N * (2 * ⌊u⌋₊ + 1)^d)
  let δ := 2 * Real.sqrt 2 * Real.exp (-u/(2*C))
  let b := 2 * Real.sqrt (Real.exp 1 * feedbackTolerance W ε)
  have hk (i : Fin m) : (S i).card ≤ N := by simpa using Finset.card_le_univ (S i)
  have hf : Real.exp (feedbackExponent (2^q) * β * m) ≤
      Real.exp (feedbackExponent (2^N) * β * m) := by
    have hq : q ≤ N := min_le_left _ _
    gcongr
    exact feedbackExponent_mono (Nat.pow_le_pow_right (by decide) hq)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hd : 0 ≤ δ := by dsimp only [δ]; positivity
  have hw : 0 < W := transportWeight_pos N β hn
  refine (transported_readout hs hk hH hψ hβ hn ht (show 0 ≤ u from le_max_left _ _)
    hc read hr).trans ?_
  calc
    _ ≤ ((n*m:ℕ):ℝ) * (8*δ + b) * Real.exp (feedbackExponent (2^N) * β * m) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ (δ + b) * W := by
      dsimp only [W, transportWeight]
      linarith only [show 0 ≤ (n*m:ℕ) * b * Real.exp (feedbackExponent (2^N) * β * m)
        from by positivity]
    _ ≤ ε := feedback_budget hw hC hε

end Qatlib.Papers.QImagTime19.MainResults.LocalSolver
