/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Estimate.DegreeAngle
public import Qatlib.Papers.QAOACSP16.MainResults.Fourier.Transfer
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixed supports and the actual full-objective measurement

The choice may depend on the predicate distributions but is fixed
before the random parameters are drawn. This includes the full-scope
case of Section 4.2. Coincident selected supports are permitted.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults

open PredicateFour.CSPModel PredicateFour.CSPFamily Readout

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]

/-- A nonempty support chosen inside each declared scope. -/
structure Selection (F : CSPFamily V P) where
  /-- Sites of the chosen monomial at each clause. -/
  pick : Fin F.m → Finset V
  /-- No selected term is constant. -/
  active : ∀ i, (pick i).Nonempty
  /-- The preparation does not introduce sites outside a constraint. -/
  inside : ∀ i, pick i ⊆ F.scope i

namespace Selection

variable {F : CSPFamily V P} (T : Selection F)

/-- The exact specialization in Eq. (4.20). -/
def full (F : CSPFamily V P) (h : ∀ i, (F.scope i).Nonempty) : Selection F where
  pick := F.scope
  active := h
  inside _ := Finset.Subset.refl _

/-- A coefficient of the randomly chosen predicate, whether or
not it is used by the phase separator. -/
def factor (F : CSPFamily V P) (i : Fin F.m) (S : Finset V) (p : P) :=
  Walsh.coeff (F.pred i p).val S

/-- The truncated diagonal Hamiltonian and its parameter laws. -/
def drive : Drive V P F.m where
  support := T.pick
  active := T.active
  law _ := F.law
  amplitude i := factor F i (T.pick i)

/-- For typical predicates all measured nonconstant projections
are centered, including the selected ones. -/
theorem factor_centered (ht : F.Typical) (i : Fin F.m) {S : Finset V} (hs : S.Nonempty) :
    F.law.expect (factor F i S) = 0 :=
  (Walsh.typical_iff _ _).mp (ht i) S hs

/-- The selected amplitudes obey the required centering condition. -/
theorem centered (ht : F.Typical) : T.drive.centered :=
  fun i => factor_centered ht i (T.active i)

/-- Every selected coefficient lies between minus and plus one half. -/
theorem bounded (hb : F.BooleanValues) : T.drive.bounded :=
  fun i p => Walsh.bounded (hb i p) (T.active i)

/-- Truncation cannot increase the occurrence bound. -/
theorem degree {D : ℕ} (hd : F.BoundedDegree D) : T.drive.degree D := by
  intro v
  refine (Finset.card_le_card ?_).trans (hd v)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,T.inside i (Finset.mem_filter.mp hi).2⟩

/-- Total variance of the selected centered coefficients. -/
def mass := ∑ i, T.drive.second i

/-- A uniform per-clause lower bound implies the weaker averaged
nondegeneracy used in the performance theorem. -/
theorem mass_lower {v : ℝ} (hv : ∀ i, v ≤ T.drive.second i) : v * F.m ≤ T.mass := by
  unfold mass
  refine le_trans (b := ∑ _i : Fin F.m, v) ?_ (Finset.sum_le_sum fun i _ => hv i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

variable (β γ : ℝ) (i : Fin F.m) (ω : Fin F.m → P)

/-- The expectation of the full predicate at a specified clause. -/
def clause := born (T.drive.cost ω) β γ (F.pred i (ω i)).val

/-- Excess over the realized uniform baseline at the clause. -/
def increment := T.clause β γ i ω - constraintMean (F.pred i (ω i))

/-- Born expectation of the entire full objective. -/
def output := born (T.drive.cost ω) β γ (satValue (F.instance ω))

/-- The per-instance improvement in total number of satisfied clauses. -/
def advantage := T.output β γ ω - mu (F.instance ω) * F.m

/-- Linearity at the actual truncated preparation cost. -/
theorem output_sum : T.output β γ ω = ∑ j, T.clause β γ j ω := by
  unfold output clause born satValue
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

/-- Subtract each sampled predicate's own mean. -/
theorem advantage_sum : T.advantage β γ ω = ∑ j, T.increment β γ j ω := by
  have hm : (F.m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr F.hm.ne'
  rw [advantage,output_sum]
  change _ - ((∑ j, constraintMean (F.pred j (ω j))) / F.m) * F.m = _
  rw [div_mul_cancel₀ _ hm]
  simp only [increment,Finset.sum_sub_distrib]

/-- The expected excess includes all the unselected monomials. -/
theorem contribution_sum :
    F.instanceLaw.expect (T.increment β γ i) =
      ∑ S ∈ (F.scope i).powerset.erase ∅, T.drive.contribution i (factor F i S) γ S β := by
  have h (ω : Fin F.m → P) :
      T.increment β γ i ω =
      ∑ S ∈ (F.scope i).powerset.erase ∅, factor F i S (ω i) *
        born (T.drive.cost ω) β γ (PredicateFour.Typicality.charFun S) := by
    rw [increment,clause,excess,F.pred_scope]
    rfl
  unfold Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect
  simp only [h,Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

end Selection

end Qatlib.Papers.QAOACSP16.MainResults
