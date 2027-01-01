/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.UniformArity.CounterBounds
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# No uniform single exponential for the stronger root-degree statements

Both examples have arity h+1 and meet the one-variable intersection
restriction of Definition 4. They are outside a reading of reference 5
that excludes three pairwise intersecting clauses with a common site.
The claims concern the printed arithmetic mean and uniformity in k.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.GridExample

open PredicateFour.Typicality Dependence

private theorem many {h : ℕ} (hh : 3 ≤ h) :
    3 ≤ Arity.sparse h ∧ 3 ≤ Arity.dense h := by
  have he : 3 ≤ Arity.sparse h := le_trans (by decide : 3 ≤ 2^2)
    (Nat.pow_le_pow_right (by decide) (show 2 ≤ h-1 by omega))
  exact ⟨he,he.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^h))⟩

/-- For arbitrarily large k=h+1 a fixed active group violates the
proposed exp(−Ck) lower coefficient in (6.15), for either tie bit. -/
theorem equation615_counterexample {C : ℝ} (hc : 0 < C) (N : ℕ) :
    ∃ (h d m : ℕ) (hh : 3 ≤ h) (hm : 0 < m) (e : Fin m ≃ Center h 1 × Fin d),
      N ≤ h ∧ 3 ≤ d ∧ 2*(d:ℝ) = Holes.size h ∧
      (family e hm hh).Typical ∧ Function.Injective (scope e) ∧
      (∀ i j, i ≠ j → (scope e i ∩ scope e j).card ≤ 1) ∧
      (∀ i p, Walsh.coeff ((family e hm hh).pred i p).val (scope e i) ≠ 0) ∧
      ¬ Arity.NoTriple (scope e) ∧
      ∀ c b, uniformCube.expect (fun x => MeanRule.response (family e hm hh) (Sum.inl c)
        allCenters x b) <
      Real.exp (-C*((h:ℝ)+1)) * Real.sqrt (Greedy.active (scope e) allCenters (Sum.inl c)).card := by
  obtain ⟨h,hn,hh,hr⟩ := Arity.fast hc N
  have hh' : 3 ≤ h := by omega
  obtain ⟨hd,_,hd',_⟩ := Arity.counts (show 0 < h by omega)
  obtain ⟨m,hm,⟨e⟩⟩ := number h (by decide : 0 < 1) hd
  exact ⟨h,_,m,hh',hm,e,hn,(many hh').1,hd',typical e hm hh',distinct e (by omega),
    fun _ _ hij => overlap e hij,top e hm hh',excluded e (by decide) (many hh').1,
    fun c b => group_lt e hm hh' c b hd hd' hr⟩

/-- Arbitrarily large arities violating the first root-degree inequality
in (6.19) with any exp(−Ck) coefficient. The statement quantifies over
all fixed tie vectors. It makes no failure claim for m/√D alone. -/
theorem equation619_counterexample {C : ℝ} (hc : 0 < C) (N : ℕ) :
    ∃ (h s d m : ℕ) (hh : 3 ≤ h) (hm : 0 < m) (e : Fin m ≃ Center h s × Fin d),
      N ≤ h ∧ 3 ≤ d ∧ d ≤ s ∧ 2*(d:ℝ) = Holes.size h * Holes.size h ∧
      (family e hm hh).Typical ∧ Function.Injective (scope e) ∧
      (family e hm hh).BoundedDegree s ∧ (∃ v, (atVertex (scope e) v).card = s) ∧
      (∀ i, (scope e i).card = h+1) ∧
      (∀ i p, Walsh.coeff ((family e hm hh).pred i p).val (scope e i) ≠ 0) ∧
      (∀ i j, i ≠ j → (scope e i ∩ scope e j).card ≤ 1) ∧
      ¬ Arity.NoTriple (scope e) ∧
      ∀ b, Centered.average (family e hm hh) b <
        Real.exp (-C*((h:ℝ)+1)) * (∑ v, Real.sqrt (atVertex (scope e) v).card) := by
  obtain ⟨h,hn,hh,hr⟩ := Arity.fast hc N
  have hh' : 3 ≤ h := by omega
  obtain ⟨_,hd,_,hd'⟩ := Arity.counts (show 0 < h by omega)
  obtain ⟨s,hs,hds,hb⟩ := Arity.long_fiber h (Arity.dense h)
  obtain ⟨m,hm,⟨e⟩⟩ := number h hs hd
  obtain ⟨hbound,hatt⟩ := attained e hm hh' hs hd hds
  exact ⟨h,s,_,m,hh',hm,e,hn,(many hh').2,hds,hd',typical e hm hh',distinct e (by omega),
    hbound,hatt,arity e,top e hm hh',fun _ _ hij => overlap e hij,
    excluded e hs (many hh').2,fun b => total_lt e hm hh' b hs hd hd' hr hb⟩

end Qatlib.Papers.QAOACSP16.MainResults.GridExample
