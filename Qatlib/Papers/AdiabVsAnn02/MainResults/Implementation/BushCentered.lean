/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushChainSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixed and minimizing schedules share one limit and one energy shift

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- A physical schedule approaching the unique limiting minimizing detuning. -/
def Centered (S : ℕ → ℝ) := Tendsto (detune S) atTop (𝓝 best)

/-- A single positive-energy reference shift common to both schedules and levels. -/
def reserveAt := shiftBy best

/-- The corresponding shifted physical level in oscillator units. -/
def levelAt (q : Bool) (S : ℕ → ℝ) (n : ℕ) := value q n (S n) reserveAt

/-- The trial schedule is centered by construction. -/
theorem trial_centered : Centered (fun n => windowAt n best) :=
  tendsto_const_nhds.congr' (Eventually.of_forall fun _ => (offset_window _ _).symm)

/-- So is every choice of physical optimizers, by the unique scalar minimizer. -/
theorem optimal_centered (h : ∀ᶠ n in atTop, optimal n (S n)) : Centered S := selected h

/-- A centered sequence has bounded scaled detuning. -/
theorem Centered.near (h : Centered S) : NearTime S := near_of_bounded (bounded_rate h)

/-- Both choices eventually enter the interval where the scalar lower bound holds. -/
theorem Centered.band (h : Centered S) : ∀ᶠ n in atTop, Band (parameter S n) := by
  obtain ⟨hl,hu⟩ := SectionTest.near_sample target_value
  have ht : Tendsto (parameter S) atTop (𝓝 target) := Tendsto.const_mul _ h
  exact ht.eventually (Icc_mem_nhds (by linarith only [hl] : (0.20308:ℝ) < target)
    (by linarith only [hu] : target < 0.203281))

/-- The uniform confining potential and physical interpolation interval
are available with the same shift. -/
theorem Centered.safe (h : Centered S) : ∀ᶠ n in atTop, Safe n (S n) reserveAt := by
  apply ActionRate.all_limits
  intro U hU
  have hw : Window U S best reserveAt := ⟨hU,Tendsto.mono_left h hU,shift_high _⟩
  exact hw.safe

/-- Bounded scaled energies hold for the actual ordered physical levels. -/
theorem Centered.energy (h : Centered S) (q : Bool) : Rate 0 (levelAt q S) := by
  have ht : Tendsto (levelAt q S) atTop (𝓝 (scalar q best reserveAt)) := by
    apply at_infinity
    intro U hU
    have hw : Window U S best reserveAt := ⟨hU,Tendsto.mono_left h hU,shift_high _⟩
    exact hw.limit q
  exact bounded_rate ht

/-- Both members of the physical doublet satisfy a common spectral cap. -/
theorem Centered.cap (h : Centered S) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ q, levelAt q S n+1 ≤ K := by
  obtain ⟨C,hC,hc⟩ := (h.energy false).bound
  obtain ⟨D,hD,hd⟩ := (h.energy true).bound
  refine ⟨C+D+1,by positivity,?_⟩
  filter_upwards [hc,hd] with n hn hm q
  cases q
  · linarith only [(abs_le.mp hn).2,hD]
  linarith only [(abs_le.mp hm).2,hC]

/-- Moment bounds on any sequence of actual physical eigenvectors. -/
theorem Centered.control (h : Centered S) (hf : ∀ᶠ n in atTop, PhysicalState n (S n) q (F₁ n)) :
    Moments (fun n => n+1) point (fun n i => mass₂ (F₁ n i)) ∧
    Moments id point (fun n i => conduct n (S n) i*mass₂ (F₁ n (i+1)-F₁ n i)) := by
  obtain ⟨K,hK,hk⟩ := h.cap
  apply chain_moments (X := Oscillator.mesh) hK
  filter_upwards [h.safe,hf,hk] with n hs hn hm
  exact hn.chain hs (hm q)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
