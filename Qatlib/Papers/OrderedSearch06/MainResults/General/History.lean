/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.General.Query

@[expose] public section

/-!
# A Laurent history with an open final state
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
variable [NeZero n] [Fintype ι]

/-- Coefficients are fixed only for steps strictly before the current
state. The current state need agree with them only on the last transition
grid. This lets an arbitrary unitary change all workspace coordinates. -/
def History (m : ℕ) (F : Fin n → QState ι) : Prop :=
  (∀ j, Normalized (F j)) ∧
  (m = 0 → ∀ j, F j = F 0) ∧
  ∃ q : ℕ → Fin n → ℝ,
    (0 < m → q 0 = fejerCoeffs n) ∧
    (∀ t < m, q t 0 = 1 ∧ Positive (q t)) ∧
    (∀ t, 0 < t → t < m → matchAt t (q t) (q (t-1))) ∧
    (0 < m → ∀ z : ℂ, z^n = (-1:ℂ)^m → profile F z = laurentEval (q (m-1)) z)

/-- An arbitrary normalized initial state, with no input information. -/
theorem initial {ψ : QState ι} (h : Normalized ψ) :
    History 0 (fun _ : Fin n => ψ) := by
  exact ⟨fun _ => h,fun _ _ => rfl,fun _ => fejerCoeffs n,fun _ => rfl,
    fun _ he => by omega, fun _ _ he => by omega, fun he => by omega⟩

variable [DecidableEq ι] {m : ℕ} {F : Fin n → QState ι}

/-- An input-independent gate preserves the open endpoint of the history. -/
theorem gate (h : History m F) {U : Matrix ι ι ℂ} (hu : U ∈ Matrix.unitaryGroup ι ℂ) :
    History m (fun j => ApplyGate U (F j)) := by
  obtain ⟨hn,hc,q,hq,hp,hm,he⟩ := h
  refine ⟨fun j => normalized_applyGate hu (hn j),fun h₀ j => congrArg _ (hc h₀ j),
    q,hq,hp,hm,?_⟩
  intro h₀ z hz
  rw [profile,power_gate F hu,power_gate F hu]
  exact he h₀ z hz

/-- Close the old step using the workspace Gram polynomial and pass
its next-grid values to the new open endpoint. -/
theorem query (h : History m F) (a : ι → Fin n) {s : ι → ℂ} (hs : ∀ i, ‖s i‖ = 1) :
    History (m+1) (fun j => ApplyGate (oracle a s j) (F j)) := by
  obtain ⟨hn,hc,q,hq,hp,hm,he⟩ := h
  refine ⟨fun j => normalized_applyGate (oracle_unitary a hs j) (hn j),
    fun h₀ => by omega,fun t => if t < m then q t else poly a F m,?_,?_,?_,?_⟩
  · intro _
    by_cases e : m = 0
    · subst m
      simpa using poly_start a hn (hc rfl)
    · simpa [show 0 < m by omega] using hq (by omega)
  · intro t ht
    by_cases e : t < m
    · simpa [e] using hp t e
    · simpa [e] using And.intro (poly_mean a hn m) (poly_positive a F m)
  · intro t h₀ ht
    have hv : t-1 < m := by omega
    by_cases e : t < m
    · simpa [e,hv] using hm t h₀ e
    · have et : t = m := by omega
      subst t
      simp only [lt_self_iff_false,ite_false,hv,ite_true]
      exact fun z hz => (poly_grid a F m hz).trans (he h₀ z hz)
  · intro _ z hz
    simp only [Nat.add_sub_cancel,lt_self_iff_false,ite_false]
    rw [← poly_query a hs F m]
    exact (poly_grid _ _ _ hz).symm

end Qatlib.Papers.OrderedSearch06.MainResults.General
