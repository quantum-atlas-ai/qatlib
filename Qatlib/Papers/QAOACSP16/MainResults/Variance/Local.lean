/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Variance.Incidence
public import Qatlib.Papers.QAOACSP16.MainResults.Performance.Selection
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The actual one-layer circuit is local in the sampled predicates

A change outside the clauses touching a measured scope cancels
from every relative cost phase. Together with independence this
proves the zero-covariance step in Eq. (4.32).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Dependence

open PredicateFour.Typicality PredicateFour.CSPModel Readout

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] {m : ℕ}
variable (R : Fin m → Finset V) (A : Drive V P m)
variable (hs : ∀ i, A.support i ⊆ R i) (β γ : ℝ)
include hs

/-- Identical parameters on the relevant indices give the same
expectation for every character on the observed scope. -/
theorem local_character (i : Fin m) {S : Finset V} (hS : S ⊆ R i) :
    uses (labels R i) (fun ω => born (A.cost ω) β γ (charFun S)) := by
  intro ω ψ he
  apply Complex.ofReal_inj.mp
  rw [expansion,expansion]
  refine Finset.sum_congr rfl fun F hF => congrArg (weight β S F * ·) ?_
  unfold term
  congr 1
  funext x
  rw [Drive.phase,Drive.phase]
  refine congrArg ((charFun S x : ℂ) * ·) (Finset.prod_congr rfl fun j hj => ?_)
  obtain ⟨t,ht⟩ := (Finset.mem_filter.mp hj).2
  obtain ⟨v,hv⟩ : (A.support j ∩ F).Nonempty := Finset.card_pos.mp (by omega)
  have h₁ := hS (Finset.mem_powerset.mp hF (Finset.mem_inter.mp hv).2)
  have h₂ := hs j (Finset.mem_inter.mp hv).1
  rw [he j (touch R h₁ h₂)]

/-- The entire random predicate can be read, including all
unselected monomials of its Fourier expansion. -/
theorem local_predicate (i : Fin m) (Q : P → Predicate V)
    (hQ : ∀ p, (Q p).scope = R i) :
    uses (labels R i) (fun ω => born (A.cost ω) β γ (Q (ω i)).val) := by
  intro ω ψ he
  have hi := he i (self R ((A.active i).mono (hs i)))
  change born (A.cost ω) β γ (Q (ω i)).val = born (A.cost ψ) β γ (Q (ψ i)).val
  rw [hi]
  have h : born (A.cost ω) β γ (Q (ψ i)).val - constraintMean (Q (ψ i)) =
      born (A.cost ψ) β γ (Q (ψ i)).val - constraintMean (Q (ψ i)) := by
    rw [excess,excess,hQ]
    exact Finset.sum_congr rfl fun S hS => congrArg (_ * ·)
      (local_character R A hs β γ i (Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2) ω ψ he)
  linarith

end Qatlib.Papers.QAOACSP16.MainResults.Dependence
