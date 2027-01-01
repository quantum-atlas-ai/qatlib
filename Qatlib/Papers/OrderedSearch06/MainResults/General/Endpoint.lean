/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.History

@[expose] public section

/-!
# Completion of the Laurent program from exact output states
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.General

open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Finset

variable {n k : ℕ} {ι : Type*}

open Qatlib.Papers.OrderedInsert99.MainResults.Circle
variable [NeZero n] [Fintype ι] {m : ℕ} {F : Fin n → QState ι}

/-- A family containing just one state can distinguish only one input.
This also handles the degenerate zero-query, one-input endpoint. -/
theorem zero_input (hc : ∀ j, F j = F 0) (hf : Exact F) :
    fejerCoeffs n = last n := by
  funext j
  have h : j = 0 := by
    by_contra he
    have hh := hf j 0
    rw [ite_eq_right he,hc j,hf 0 0,ite_eq_left rfl] at hh
    exact one_ne_zero hh
  subst j
  simp [fejerCoeffs,last,NeZero.ne n]

/-- Replace the open endpoint by the constant one polynomial.
The same constant gives every remaining step when the budget is larger. -/
theorem complete (h : History m F) (hf : Exact F) (hk : m ≤ k) :
    exactTIProgram n k := by
  obtain ⟨_,hc,q,hq,hp,hm,he⟩ := h
  refine ⟨fun t => if t < m then q t else last n,?_,?_,?_,?_,?_⟩
  · by_cases e : 0 < m
    · simpa [e] using hq e
    · simpa [e] using (zero_input (hc (by omega)) hf).symm
  · simp only [ite_eq_right (not_lt.mpr hk)]
    refine ⟨by simp [last],fun j hj => ?_⟩
    have e : j.val ≠ 0 := fun he => (ne_of_gt hj) (Fin.ext he)
    simp [last,e]
  · intro t _
    by_cases e : t < m
    · simpa [e] using (hp t e).1
    · simp [e,last]
  · intro t ht z hz
    have ht₀ := (mem_Icc.mp ht).1
    by_cases e : t < m
    · simpa [e,show t-1 < m by omega] using hm t ht₀ e z hz
    by_cases et : t = m
    · subst t
      have h1 := profile_exact hf (norm_eq_one_of_twisted_root (NeZero.pos n) m hz)
      simp only [lt_self_iff_false,ite_false,show m-1 < m by omega,ite_true,terminal_value]
      exact h1.symm.trans (he ht₀ z hz)
    · simp [e,show ¬ t-1 < m by omega]
  · intro t _
    by_cases e : t < m
    · simpa [e,Positive] using (hp t e).2
    · simpa [e,Positive] using terminal_pos n

variable [DecidableEq ι]

/-- The prefix invariant follows the actual query count, even with
consecutive gates, consecutive queries or an empty circuit. -/
theorem history_run (a : ι → Fin n) {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1)
    (C : Circuit ι) (hu : IsUnitaryCircuit C) (h : History m F) :
    History (m + QueryCount C) (fun j => Run (oracle a s j) C (F j)) := by
  induction C generalizing m F with
  | nil => simpa [QueryCount,Run] using h
  | cons step C ih =>
    cases step with
    | gate U =>
      obtain ⟨hU,hC⟩ := (isUnitaryCircuit_gate U C).mp hu
      exact ih hC (gate h hU)
    | query =>
      have hC := (isUnitaryCircuit_query C).mp hu
      rw [show m + QueryCount (Step.query :: C) = m+1+QueryCount C by
        rw [QueryCount]; omega]
      exact ih hC (query h a hs)

/-- Orthogonal outputs force feasibility of the exact paper SDP
without requiring any covariance of the circuit gates. -/
theorem of_orthogonal (a : ι → Fin n) {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1)
    {C : Circuit ι} (hu : IsUnitaryCircuit C) {ψ : QState ι} (hp : Normalized ψ)
    (hq : QueryCount C ≤ k) (hf : Exact (fun j => Run (oracle a s j) C ψ)) :
    PaperSDP n k := by
  apply Recursion.characterization.mpr
  exact complete (history_run a hs C hu (initial hp)) hf (by simpa using hq)

end Qatlib.Papers.OrderedSearch06.MainResults.General
