/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Critical.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite real scales along an ultrafilter of physical sizes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Critical

open Real Coherent Tunneling Matrix Finset BushGap
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z p ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {L K P : ℕ → ℕ} {C R T : ℕ → Fin 2} {X : ℕ → Shape} {x : ℝ}

/-- A quantity bounded in absolute value along the chosen ultrafilter. -/
def Limited (U : Ultrafilter ℕ) (F : ℕ → ℝ) := ∃ r : ℝ, ∀ᶠ n in U, |F n| ≤ r

/-- Bounded quantities have finite real limits along an ultrafilter. -/
theorem Limited.limit (h : Limited U F) : ∃ a : ℝ, Tendsto F U (𝓝 a) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨a,_,ha⟩ := compact_limit (S := F) (a := -r) (b := r)
    (hr.mono fun _ hh => abs_le.mp hh)
  exact ⟨a,ha⟩

/-- Every finite limiting value yields a uniform bound along the ultrafilter. -/
theorem limited (h : Tendsto F U (𝓝 a)) : Limited U F :=
  ⟨|a|+1,(h.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ e => e.le⟩

/-- The only alternative to a finite limit is divergence in absolute value. -/
theorem unlimited (h : ¬Limited U F) : Tendsto (fun n => |F n|) U atTop := by
  rw [tendsto_atTop]
  intro r
  have he : ¬∀ᶠ n in U, |F n| ≤ r := fun hv => h ⟨r,hv⟩
  exact (Ultrafilter.eventually_not.mpr he).mono fun _ hh => (lt_of_not_ge hh).le

/-- Convergence to zero of a bounded quantity divided by an unbounded positive scale. -/
theorem Limited.div_top (h : Limited U F) (hg : Tendsto G U atTop) :
    Tendsto (fun n => F n/G n) U (𝓝 0) := by
  obtain ⟨_,hf⟩ := h.limit
  exact hf.div_atTop hg

/-- Bounded multiplication preserves a vanishing scale. -/
theorem Limited.vanish (h : Limited U F) (hg : Tendsto G U (𝓝 0)) :
    Tendsto (fun n => F n*G n) U (𝓝 0) := by
  obtain ⟨_,hf⟩ := h.limit
  simpa only [mul_zero] using hf.mul hg

/-- Replacement by an eventually equal sequence. -/
theorem Limited.congr (h : Limited U F) (he : ∀ᶠ n in U, F n = G n) : Limited U G := by
  obtain ⟨a,ha⟩ := h.limit
  exact limited (ha.congr' he)

/-- Domination by a bounded positive comparison sequence. -/
theorem Limited.le (h : Limited U F) (he : ∀ᶠ n in U, |G n| ≤ F n) : Limited U G := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,(he.and hr).mono fun _ hh => hh.1.trans ((le_abs_self _).trans hh.2)⟩

/-- Boundedness of the square implies boundedness of the scalar. -/
theorem limited_of_sq (h : Limited U (fun n => F n^2)) : Limited U F := by
  obtain ⟨r,hr⟩ := h
  exact ⟨√r,hr.mono fun _ hh => abs_le_sqrt ((le_abs_self _).trans hh)⟩

/-- Divergence of a positive sequence if it has no finite bound. -/
theorem unlimited_pos (hp : ∀ᶠ n in U, 0 ≤ F n) (h : ¬Limited U F) : Tendsto F U atTop :=
  (unlimited h).congr' (hp.mono fun _ hh => abs_of_nonneg hh)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Critical
