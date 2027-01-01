/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.Counterexamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The counterexamples allow arbitrary independent tie distributions

A fixed positive prefactor does not salvage either exponential rate.
The input family is chosen first, before any choice of the tie law.
This includes independent fair bits, dependent bits in a fixed vector,
and deterministic fallbacks.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.GridExample

open PredicateFour.Typicality Dependence Greedy
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

private theorem stronger {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ h : ℕ,
      Real.exp (-B*((h:ℝ)+1)) < a * Real.exp (-C*((h:ℝ)+1)) := by
  refine ⟨|C|+|Real.log a|+1,by positivity,fun h => ?_⟩
  nth_rw 2 [← Real.exp_log ha]
  rw [← Real.exp_add,Real.exp_lt_exp]
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self C)
    (by positivity : 0 ≤ (h:ℝ)+1)
  have h₂ := mul_nonneg (abs_nonneg (Real.log a)) (Nat.cast_nonneg (α := ℝ) h)
  linarith only [h₁,h₂,neg_le_abs (Real.log a),Nat.cast_nonneg (α := ℝ) h]

private theorem law_bound {X : Type} [Fintype X] (L : FinDist X) (g : X → ℝ)
    {p q r : ℝ} (he : p < q) (hr : 0 < r) (hg : ∀ b, g b < p*r) :
    L.expect g < q*r :=
  ((Avg.mono L fun b => (hg b).le).trans_eq (Avg.constant L _)).trans_lt
    (mul_lt_mul_of_pos_right he hr)

/-- No exponential with a fixed positive prefactor gives (6.15)
for all arities on the broad full-scope interpretation. -/
theorem group_ties {a : ℝ} (ha : 0 < a) (C : ℝ) (N : ℕ) :
    ∃ (h d m : ℕ) (hh : 3 ≤ h) (hm : 0 < m) (e : Fin m ≃ Center h 1 × Fin d),
      N ≤ h ∧ 3 ≤ d ∧ (family e hm hh).Typical ∧ ¬ Arity.NoTriple (scope e) ∧
      ∀ c (L : FinDist (Site h 1 d → Bool)),
        L.expect (fun b => uniformCube.expect (fun x =>
          MeanRule.response (family e hm hh) (Sum.inl c) allCenters x b)) <
        a*Real.exp (-C*((h:ℝ)+1))*Real.sqrt (active (scope e) allCenters (Sum.inl c)).card := by
  obtain ⟨B,hb,he⟩ := stronger ha C
  obtain ⟨h,d,m,hh,hm,e,hn,hd,_,ht,_,_,_,hex,hgain⟩ := equation615_counterexample hb N
  refine ⟨h,d,m,hh,hm,e,hn,hd,ht,hex,fun c L => law_bound L _ (he h) ?_ (hgain c)⟩
  rw [active_all,center_degree]
  exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))

/-- The first inequality in (6.19) fails in the same uniform-in-k
sense, even after averaging an arbitrary independent fallback. -/
theorem total_ties {a : ℝ} (ha : 0 < a) (C : ℝ) (N : ℕ) :
    ∃ (h s d m : ℕ) (hh : 3 ≤ h) (hm : 0 < m) (e : Fin m ≃ Center h s × Fin d),
      N ≤ h ∧ 3 ≤ d ∧ d ≤ s ∧ (family e hm hh).Typical ∧ ¬ Arity.NoTriple (scope e) ∧
      ∀ L : FinDist (Site h s d → Bool), L.expect (Centered.average (family e hm hh)) <
        a*Real.exp (-C*((h:ℝ)+1)) * (∑ v, Real.sqrt (atVertex (scope e) v).card) := by
  obtain ⟨B,hb,he⟩ := stronger ha C
  obtain ⟨h,s,d,m,hh,hm,e,hn,hd,hds,_,ht,_,_,_,_,_,_,hex,hgain⟩ :=
    equation619_counterexample hb N
  refine ⟨h,s,d,m,hh,hm,e,hn,hd,hds,ht,hex,fun L => law_bound L _ (he h) ?_ hgain⟩
  let c : Center h s := fun _ => ⟨0,by omega⟩
  exact (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨c⟩)).trans_le (roots e (by omega))

end Qatlib.Papers.QAOACSP16.MainResults.GridExample
