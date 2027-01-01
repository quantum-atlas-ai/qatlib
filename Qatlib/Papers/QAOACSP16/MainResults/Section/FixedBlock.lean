/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Greedy.Moments
public import Qatlib.Papers.QAOACSP16.MainResults.Estimate.DegreeAngle
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Adding one independent term to a fixed block of labels

Sine and cosine addition give exact recurrences. An extra real
factor on the marked coordinate may be correlated with its phase.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Fixed

open Readout Dependence Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V P : Type} [Fintype P] {m : ℕ}
variable (A : Drive V P m) (γ : ℝ)

/-- A single random phase in (A.5)–(A.7). -/
def turn (i : Fin m) (p : P) := 2*γ*A.amplitude i p

/-- Weighted cosine for the marked label, before merging. -/
def localCos (i : Fin m) (b : P → ℝ) :=
  (A.law i).expect fun p => b p * Real.cos (turn A γ i p)

/-- Weighted sine for the marked label, before merging. -/
def localSin (i : Fin m) (b : P → ℝ) :=
  (A.law i).expect fun p => b p * Real.sin (turn A γ i p)

/-- Total phase contributed by a fixed set. -/
def total (S : Finset (Fin m)) (ω : Fin m → P) := 2*γ*subtotal A.amplitude S ω

variable [DecidableEq P]

/-- Expected cosine on a selected set. -/
def cosine (S : Finset (Fin m)) := A.samples.expect fun ω => Real.cos (total A γ S ω)

/-- Expected sine on a selected set. -/
def sine (S : Finset (Fin m)) := A.samples.expect fun ω => Real.sin (total A γ S ω)

variable {S : Finset (Fin m)} {i : Fin m}

private theorem factor (hi : i ∉ S) (g : P → ℝ) (f : ℝ → ℝ) :
    A.samples.expect (fun ω => g (ω i) * f (total A γ S ω)) =
      (A.law i).expect g * A.samples.expect (fun ω => f (total A γ S ω)) := by
  have h₁ : uses {i} (fun ω : Fin m → P => g (ω i)) :=
    fun _ _ h => congrArg g (h _ (Finset.mem_singleton_self i))
  have h₂ : uses S (fun ω => f (total A γ S ω)) := by
    intro ω ψ h
    exact congrArg f (congrArg (2*γ * ·) (Finset.sum_congr rfl fun j hj =>
      congrArg (A.amplitude j) (h _ hj)))
  rw [Drive.samples,independent A.law h₁ h₂ (Finset.disjoint_singleton_left.mpr hi),
    independentSampleLaw_expect_coord _ i g]

/-- Exact cosine identity, clipping neither phase nor amplitude. -/
theorem cosine_step (hi : i ∉ S) (b : P → ℝ) :
    A.samples.expect (fun ω => b (ω i) * Real.cos (total A γ (insert i S) ω)) =
      localCos A γ i b * cosine A γ S - localSin A γ i b * sine A γ S := by
  have he (ω : Fin m → P) :
      b (ω i) * Real.cos (total A γ (insert i S) ω) =
        b (ω i)*Real.cos (turn A γ i (ω i))*Real.cos (total A γ S ω) -
        b (ω i)*Real.sin (turn A γ i (ω i))*Real.sin (total A γ S ω) := by
    rw [total,subtotal,Finset.sum_insert hi,mul_add,Real.cos_add,turn,total,subtotal]
    ring
  rw [funext he,Avg.sub,
    factor A γ hi (fun p => b p*Real.cos (turn A γ i p)) Real.cos,
    factor A γ hi (fun p => b p*Real.sin (turn A γ i p)) Real.sin]
  rfl

/-- Exact sine identity with the same weight on the same draw. -/
theorem sine_step (hi : i ∉ S) (b : P → ℝ) :
    A.samples.expect (fun ω => b (ω i) * Real.sin (total A γ (insert i S) ω)) =
      localSin A γ i b * cosine A γ S + localCos A γ i b * sine A γ S := by
  have he (ω : Fin m → P) :
      b (ω i) * Real.sin (total A γ (insert i S) ω) =
        b (ω i)*Real.sin (turn A γ i (ω i))*Real.cos (total A γ S ω) +
        b (ω i)*Real.cos (turn A γ i (ω i))*Real.sin (total A γ S ω) := by
    rw [total,subtotal,Finset.sum_insert hi,mul_add,Real.sin_add,turn,total,subtotal]
    ring
  rw [funext he,Avg.add,
    factor A γ hi (fun p => b p*Real.sin (turn A γ i p)) Real.cos,
    factor A γ hi (fun p => b p*Real.cos (turn A γ i p)) Real.sin]
  rfl

end Qatlib.Papers.QAOACSP16.MainResults.Fixed
