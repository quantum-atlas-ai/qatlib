/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Envelope
public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform error obstruction for all short physical words
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace PolynomialGauge
open DomainFlow.Gauge Polynomial
open scoped ContDiff
open UniformSpace (Completion)

/-- A positive lower bound on the normalized input for all
words containing at most n pulses at arbitrary signed times.
The comparison permits an arbitrary phase on the target. -/
theorem lower (n d : ℕ) (hd : 2*n+1 < d) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ w : List (Gate (Completion Packet)), w.length ≤ n → (∀ G ∈ w, legal d G) →
      ∀ U, Generated ((summands d).map Flow.gen).sum U → ∀ c : ℂ, ‖c‖ = 1 →
        ε ≤ ‖c • U 1 (input : Completion Packet) - product w (input : Completion Packet)‖ := by
  obtain ⟨ε,he,hf⟩ := translated_gap seed (2*n) d hd
  have hn := seed_positive
  refine ⟨‖cutoff seed‖⁻¹*ε,by positivity,fun w hw ha U hu c hc => ?_⟩
  obtain ⟨l,s,hl,hsize,hp⟩ := normal_form d w ha
  have hh := hf l hl (hsize.trans (Nat.mul_le_mul_left _ hw)) s c hc
  rw [sum_gen] at hu
  rw [hp,hu.agrees,full_action,← Completion.coe_smul,
    ← Completion.coe_sub,Completion.norm_coe,input,← Complex.coe_smul,
    map_smul,map_smul,map_smul,smul_comm c,← smul_sub,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

/-- The same obstruction in the state-error convention of (2).
Every possible signed-duration word is covered. -/
theorem no_short_word (n d : ℕ) (hd : 2*n+1 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ε < δ →
      ¬ ∃ w : List (Gate (Completion Packet)), w.length ≤ n ∧ Approximates (summands d) (input : Completion Packet) 1 ε w := by
  obtain ⟨δ,hδ,hl⟩ := lower n d hd
  refine ⟨δ,hδ,fun ε he => ?_⟩
  rintro ⟨w,hw,⟨⟨U,hu,_⟩,ha,hp⟩⟩
  have hh := hl w hw ha U hu 1 norm_one
  rw [one_smul] at hh
  exact he.not_ge (hh.trans (hp _ hu))

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
