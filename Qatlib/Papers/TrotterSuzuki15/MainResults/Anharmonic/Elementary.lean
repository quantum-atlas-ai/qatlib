/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Single-pulse bounds and the finite prefix decomposition
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable {x p A B : Operator D} {q n m : ℕ}
variable {E : ℝ → Set D} {s u : ℝ} {g : Flow D}


/-- A Taylor cut at any finite order inherits the uniform
bound from the commutator propagated by just one pulse. -/
theorem ControlledClass.elementary (h : ControlledClass x p q E)
    (hc : Relation x p) (hq : 2 ≤ q) (hg : Direction x p q g.gen)
    (hb : Weighted x p q n B) (hs : Skew B) (j : ℕ) :
    Estimate E q j (n+j*(q-2)) (fun u => conjugate g u B - DomainFlow.single g.gen B j u) := by
  have hi := h.inverse hc hq hg
  obtain ⟨C,hC,hb'⟩ := hi (hg.iterated hc hq hb j) (skew_iteration g.skew hs j)
  refine ⟨C,hC,fun s hs₀ u hu v hv => ?_⟩
  have h₁ := zero_le_one.trans hs₀
  have h₂ := hu.1
  have ht (t : ℝ) (ht : t ∈ Icc 0 u) :
      ‖iterate g.gen j B (g.act (-t) v)‖ ≤ C*s^(n+j*(q-2)) :=
    hb' s hs₀ _ ⟨v,hv,t,hu.down hs₀ ht,by simp [Flow.scale]⟩
  refine (hg.remainder hc hq hb hs v j hu.1 (by positivity) ht).trans ?_
  have hw : Trajectory.weight u j ≤ u^j := by
    unfold Trajectory.weight
    exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos j)
  exact (mul_le_mul_of_nonneg_left hw (show 0 ≤ C*s^(n+j*(q-2)) by positivity)).trans_eq (by ring)

/-- How the exact prefix remainder splits into the remainder
of the shorter word and finitely many single-pulse remainders. -/
theorem split_prefix (g : Flow D) (gs : List (Flow D)) (B : Operator D) (j : ℕ) (u : ℝ) :
    DomainFlow.transport (g::gs) u B - truncation ((g::gs).map Flow.gen) B j u =
      conjugate g u (DomainFlow.transport gs u B - truncation (gs.map Flow.gen) B j u) +
      ∑ a : Fin j, u^a.val •
        (conjugate g u (jet (gs.map Flow.gen) B a.val) -
          DomainFlow.single g.gen (jet (gs.map Flow.gen) B a.val) (j-a.val) u) := by
  rw [DomainFlow.transport,List.map_cons,truncation_cons,map_sub,truncation,map_sum]
  simp only [smul_sub,map_smul,Finset.sum_sub_distrib]
  abel

/-- The correct time order and weight after multiplying by
the power belonging to the shorter word. -/
theorem ControlledClass.prefix_term (h : ControlledClass x p q E)
    (hc : Relation x p) (hq : 2 ≤ q) (hg : Direction x p q g.gen)
    (gs : List (Flow D)) (ha : ∀ f ∈ gs, Direction x p q f.gen)
    (hb : Weighted x p q n B) (hs : Skew B) {j : ℕ} (a : Fin j) :
    Estimate E q j (n+j*(q-2)) (fun u => u^a.val •
      (conjugate g u (jet (gs.map Flow.gen) B a.val) -
        DomainFlow.single g.gen (jet (gs.map Flow.gen) B a.val) (j-a.val) u)) := by
  have hh := h.elementary hc hq hg (jet_weight hc hq gs ha hb a.val)
    (skew_jet gs hs a.val) (j-a.val)
  have he := hh.power a.val
  rw [add_assoc n,← Nat.add_mul,Nat.add_sub_of_le a.isLt.le] at he
  exact he

end Qatlib.Papers.TrotterSuzuki15.MainResults.Anharmonic
