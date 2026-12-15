/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Discrete.CspApprox.PartitionGreedy.CenteredRounding
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Expected gain of the partition greedy assignment

The variables in the fixed part have independent fair signs. For each greedy variable,
only clauses with that one greedy variable enter its score. A balanced threshold at a
median determines its sign, with independent conditional rounding at ties.

The active-clause decomposition follows [BddDegreeCSP15], Theorem 5.1.
Under the two scope restrictions in Definition 2.1, the inactive clauses contribute their
uniform baseline. The centered rule also applies to the partition sketch in
[LinZhu2016TypicalQAOA], Section 6. The quantitative bound takes score moments as
hypotheses and concerns assignment expectation.

See the fixed preprints of [Barak et al.](https://arxiv.org/abs/1505.03424v2)
and [Lin and Zhu](https://arxiv.org/abs/1601.01744v1).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Qatlib.Concepts.CspApprox.PartitionGreedy

variable {V : Type*}

/-- A local predicate given by its multilinear expansion on signs. Coefficients outside the
powerset of the scope are ignored. Real-valued predicates, including weighted CSPs, are allowed. -/
structure Clause (V : Type*) where
  /-- Variables in the scope. -/
  scope : Finset V
  /-- Fourier coefficient of a subset of the scope. -/
  coeff : Finset V → ℝ

/-- Evaluation of the local multilinear expansion, also at vectors of sign means. -/
def Clause.eval (p : Clause V) (x : V → ℝ) : ℝ :=
  ∑ S ∈ p.scope.powerset, p.coeff S * ∏ i ∈ S, x i

section Derivatives

variable [DecidableEq V]

/-- The coefficient of coordinate `j` in the affine expansion with other coordinates fixed.
On sign vectors this is half the difference of the values at the two signs of `j`. -/
def Clause.derivative (p : Clause V) (j : V) (x : V → ℝ) : ℝ :=
  ∑ S ∈ p.scope.powerset, if j ∈ S then p.coeff S * ∏ i ∈ S.erase j, x i else 0

/-- A clause derivative depends only on the remaining variables in the scope. -/
theorem Clause.derivative_congr (p : Clause V) (j : V) {x y : V → ℝ}
    (h : ∀ i ∈ p.scope.erase j, x i = y i) : p.derivative j x = p.derivative j y := by
  apply Finset.sum_congr rfl
  intro S hS
  split_ifs
  · congr 1
    exact Finset.prod_congr rfl fun i hi => h i
      (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1,
        Finset.mem_powerset.mp hS (Finset.mem_of_mem_erase hi)⟩)
  · rfl

/-- Changing the single coordinate allowed to differ changes a clause by the coordinate
difference times its discrete derivative. -/
theorem Clause.eval_sub_eq_mul_derivative (p : Clause V) (j : V) {x y : V → ℝ}
    (h : ∀ i ∈ p.scope.erase j, x i = y i) :
    p.eval y - p.eval x = (y j - x j) * p.derivative j x := by
  simp only [Clause.eval, Clause.derivative, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hs : S ⊆ p.scope := Finset.mem_powerset.mp hS
  by_cases hj : j ∈ S
  · have hp : (∏ i ∈ S.erase j, y i) = ∏ i ∈ S.erase j, x i :=
      Finset.prod_congr rfl fun i hi => (h i (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hi).1, hs (Finset.mem_of_mem_erase hi)⟩)).symm
    simp only [ite_eq_left hj]
    rw [← Finset.mul_prod_erase S y hj, ← Finset.mul_prod_erase S x hj, hp]
    ring
  · have hp : (∏ i ∈ S, y i) = ∏ i ∈ S, x i :=
      Finset.prod_congr rfl fun i hi => (h i (Finset.mem_erase.mpr
        ⟨fun e => hj (e ▸ hi), hs hi⟩)).symm
    simp [hj, hp]

/-- The affine coefficient is the half-difference of the clause values at positive and
negative values of the updated coordinate. -/
theorem Clause.derivative_eq_half_sub (p : Clause V) (j : V) (x : V → ℝ) :
    p.derivative j x =
      (p.eval (Function.update x j 1) - p.eval (Function.update x j (-1))) / 2 := by
  rw [p.eval_sub_eq_mul_derivative j (x := Function.update x j (-1))
    (y := Function.update x j 1) (fun i hi => by
    simp [Function.update_of_ne (Finset.mem_erase.mp hi).1])]
  rw [p.derivative_congr j (x := Function.update x j (-1)) (y := x) (fun i hi =>
    Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _)]
  simp only [Function.update_self]
  ring

end Derivatives

/-- Sign encoding of a Boolean assignment. -/
def bitSign (b : Bool) : ℝ := if b then 1 else -1

variable [Fintype V]

/-- The product law of independent fair bits, used both for fixed seed bits and partitions. -/
def fairBits (V : Type*) [Fintype V] : Measure (V → Bool) :=
  Measure.pi fun _ => bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- The fair bit product is a probability law. -/
instance fairBits_probability : IsProbabilityMeasure (fairBits V) := by
  unfold fairBits
  infer_instance

/-- Independent output bits with prescribed conditional sign means in `[-1, 1]`. -/
def roundingLaw (r : V → ℝ) (hr : ∀ i, |r i| ≤ 1) : Measure (V → Bool) :=
  Measure.pi fun i => bernoulliMeasure true false
    ⟨(1 + r i) / 2, by
      obtain ⟨h₁, h₂⟩ := abs_le.mp (hr i)
      constructor <;> linarith⟩

/-- A product of functions on pairwise disjoint sets of seed bits has factored expectation. -/
private theorem integral_prod_of_disjoint_support {I : Type*} (μ : V → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] (S : Finset I) (A : I → Finset V)
    (f : I → (V → Bool) → ℝ)
    (hA : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (A i) (A j))
    (hf : ∀ i ∈ S, ∀ x y, (∀ k ∈ A i, x k = y k) → f i x = f i y) :
    (∫ x, ∏ i ∈ S, f i x ∂Measure.pi μ) = ∏ i ∈ S, ∫ x, f i x ∂Measure.pi μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let B := S.biUnion A
    have hsub : S ⊆ insert i S := fun _ hk => Finset.mem_insert_of_mem hk
    have hd : Disjoint (A i) B := by
      refine Finset.disjoint_left.mpr fun k hk hB => ?_
      obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hB
      exact Finset.disjoint_left.mp (hA i (Finset.mem_insert_self _ _)
        j (hsub hj) (by rintro rfl; exact hi hj)) hk hkj
    let fill (T : Finset V) (x : T → Bool) (k : V) := if hk : k ∈ T then x ⟨k, hk⟩ else false
    have hleft (x : V → Bool) : f i (fill (A i) fun k => x k) = f i x :=
      hf i (Finset.mem_insert_self _ _) _ _ (fun k hk => by simp [fill, hk])
    have hright (x : V → Bool) : (∏ j ∈ S, f j (fill B fun k => x k)) = ∏ j ∈ S, f j x :=
      Finset.prod_congr rfl fun j hj => hf j (hsub hj) _ _ fun k hk => by
        have hk' : k ∈ B := Finset.mem_biUnion.mpr ⟨j, hj, hk⟩
        simp [fill, hk']
    have hind : iIndepFun (fun (k : V) (x : V → Bool) => x k) (Measure.pi μ) :=
      iIndepFun_pi (fun _ => measurable_id.aemeasurable)
    have hind' := iIndepFun.indepFun_finset (A i) B hd hind (fun k => measurable_pi_apply k)
    have hp := hind'.comp (measurable_of_finite (fun x => f i (fill (A i) x)))
      (measurable_of_finite (fun x => ∏ j ∈ S, f j (fill B x)))
    have he := hp.integral_fun_mul_eq_mul_integral
      (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable
    simp only [Function.comp_apply, hleft, hright] at he
    simp only [Finset.prod_insert hi]
    rw [he, ih (fun j hj k hk => hA j (hsub hj) k (hsub hk)) (fun j hj => hf j (hsub hj))]

/-- For independent bits, the expected multilinear value equals evaluation at their
coordinate sign means. -/
theorem Clause.integral_eval_pi (p : Clause V) (μ : V → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] :
    (∫ x, p.eval (fun i => bitSign (x i)) ∂Measure.pi μ) =
      p.eval (fun i => ∫ x, bitSign x ∂μ i) := by
  classical
  simp only [Clause.eval]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro S _
  rw [integral_const_mul]
  congr 1
  have hind : iIndepFun (fun (i : V) (x : V → Bool) => x i) (Measure.pi μ) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  calc
    _ = ∫ x, ∏ i : S, bitSign (x i) ∂Measure.pi μ := by
      congr 1
      funext x
      exact (Finset.prod_attach S _).symm
    _ = ∏ i : S, ∫ x, bitSign (x i) ∂Measure.pi μ :=
      (hind.precomp Subtype.val_injective).integral_fun_prod_comp
        (fun i => (measurable_pi_apply (i : V)).aemeasurable)
        (fun _ => (measurable_of_finite bitSign).aestronglyMeasurable)
    _ = ∏ i : S, ∫ x, bitSign x ∂μ i := by
      exact Finset.prod_congr rfl fun i _ =>
        integral_comp_eval (μ := μ) (i := (i : V)) (measurable_of_finite bitSign).aestronglyMeasurable
    _ = ∏ i ∈ S, ∫ x, bitSign x ∂μ i :=
      Finset.prod_attach S (fun i => ∫ x, bitSign x ∂μ i)

/-- The constant Fourier coefficient is the uniform baseline. -/
theorem Clause.integral_eval_fair (p : Clause V) :
    (∫ x, p.eval (fun i => bitSign (x i)) ∂fairBits V) = p.coeff ∅ := by
  rw [fairBits, p.integral_eval_pi]
  simp only [integral_bernoulliMeasure, bitSign, smul_eq_mul]
  have hz (S : Finset V) (hS : S ≠ ∅) :
      p.coeff S * ∏ _ ∈ S, ((1 / 2 : ℝ) * 1 + (1 - 1 / 2) * -1) = 0 := by
    have h : (1 / 2 : ℝ) * 1 + (1 - 1 / 2) * -1 = 0 := by norm_num
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    rw [Finset.prod_eq_zero hi h, mul_zero]
  rw [Clause.eval, Finset.sum_eq_single ∅]
  · simp
  · exact fun S _ hS => hz S hS
  · simp

/-- Evaluation at sign means gives the expected value under the independent rounding law. -/
theorem Clause.integral_eval_rounding (p : Clause V) (r : V → ℝ) (hr : ∀ i, |r i| ≤ 1) :
    (∫ x, p.eval (fun i => bitSign (x i)) ∂roundingLaw r hr) = p.eval r := by
  rw [roundingLaw, p.integral_eval_pi]
  congr 1
  funext i
  simp only [integral_bernoulliMeasure, bitSign, smul_eq_mul]
  change (1 + r i) / 2 * 1 + (1 - (1 + r i) / 2) * -1 = r i
  ring

/-- Integrating out the conditional output coins gives the centered value at the sign means. -/
theorem Clause.integral_eval_greedy_rounding (p : Clause V) (r : V → ℝ)
    (hr : ∀ i, |r i| ≤ 1) :
    (∫ x, p.eval (fun i => bitSign (x i)) - p.coeff ∅ ∂roundingLaw r hr) =
      p.eval r - p.coeff ∅ := by
  have : IsProbabilityMeasure (roundingLaw r hr) := by unfold roundingLaw; infer_instance
  rw [integral_sub Integrable.of_finite Integrable.of_finite, p.integral_eval_rounding]
  simp

variable {C : Type*} [Fintype C] [DecidableEq V]

/-- Every two distinct scopes intersect in at most one variable, and no three distinct
scopes intersect pairwise. -/
def TriangleFree (P : C → Clause V) : Prop :=
  (∀ a b, a ≠ b → ((P a).scope ∩ (P b).scope).card ≤ 1) ∧
  (∀ a b c, a ≠ b → b ≠ c → a ≠ c →
    ((P a).scope ∩ (P b).scope).Nonempty →
    ((P b).scope ∩ (P c).scope).Nonempty →
    Disjoint (P a).scope (P c).scope)

/-- The active clauses whose only greedy variable is `j`. -/
def activeClauses (P : C → Clause V) (G : Finset V) (j : V) : Finset C :=
  Finset.univ.filter fun c => (P c).scope ∩ G = {j}

omit [Fintype V] in
/-- Membership in the active group is exactly the unique greedy variable condition. -/
theorem mem_active_clauses {P : C → Clause V} {G : Finset V} {j : V} {c : C} :
    c ∈ activeClauses P G j ↔ (P c).scope ∩ G = {j} := by
  simp [activeClauses]

omit [Fintype V] in
/-- The unique greedy variable of an active clause lies in its scope and in the greedy part. -/
private theorem active_mem {P : C → Clause V} {G : Finset V} {j : V} {c : C}
    (hc : c ∈ activeClauses P G j) : j ∈ (P c).scope ∧ j ∈ G := by
  apply Finset.mem_inter.mp
  rw [mem_active_clauses.mp hc]
  exact Finset.mem_singleton_self j

/-- The score of a greedy variable is the sum of derivatives of its active clauses. -/
def greedyScore (P : C → Clause V) (G : Finset V) (j : V) (x : V → Bool) : ℝ :=
  ∑ c ∈ activeClauses P G j, (P c).derivative j (fun i => bitSign (x i))

/-- The seed bits read by one output coordinate. A fixed variable reads its own bit. -/
def seedSupport (P : C → Clause V) (G : Finset V) (j : V) : Finset V :=
  if j ∈ G then (activeClauses P G j).biUnion (fun c => (P c).scope.erase j) else {j}

/-- The conditional mean of every output sign after the fixed seeds have been sampled. -/
def greedyMeans (P : C → Clause V) (G : Finset V) (center tie : V → ℝ)
    (x : V → Bool) (j : V) : ℝ :=
  if j ∈ G then centeredSign (center j) (tie j) (greedyScore P G j x) else bitSign (x j)

omit [Fintype V] in
/-- Conditional output means stay in the sign interval, so they define an assignment law. -/
theorem abs_greedy_means_le_one (P : C → Clause V) (G : Finset V) (center tie : V → ℝ)
    (ht : ∀ j, |tie j| ≤ 1) (x : V → Bool) (j : V) :
    |greedyMeans P G center tie x j| ≤ 1 := by
  unfold greedyMeans
  split
  · exact abs_centered_sign_le_one (ht j)
  · cases x j <;> simp [bitSign]

omit [Fintype V] in
/-- Each output mean is a function of its designated seed support. -/
theorem greedy_means_congr (P : C → Clause V) (G : Finset V) (center tie : V → ℝ)
    (j : V) {x y : V → Bool} (h : ∀ i ∈ seedSupport P G j, x i = y i) :
    greedyMeans P G center tie x j = greedyMeans P G center tie y j := by
  by_cases hj : j ∈ G
  · simp only [greedyMeans, ite_eq_left hj]
    congr 1
    apply Finset.sum_congr rfl
    intro c hc
    apply Clause.derivative_congr
    intro k hk
    rw [h k (by simp only [seedSupport, ite_eq_left hj]; exact Finset.mem_biUnion.mpr ⟨c, hc, hk⟩)]
  · simp [greedyMeans, hj, h j (by simp [seedSupport, hj])]

omit [Fintype V] in
/-- The two triangle-free scope restrictions make the seed supports of distinct output
coordinates in an inactive clause disjoint. -/
theorem disjoint_seed_support_of_inactive {P : C → Clause V} (hP : TriangleFree P)
    {G : Finset V} {c : C} (hc : ∀ j, c ∉ activeClauses P G j)
    {i j : V} (hi : i ∈ (P c).scope) (hj : j ∈ (P c).scope) (hij : i ≠ j) :
    Disjoint (seedSupport P G i) (seedSupport P G j) := by
  classical
  have single {a : C} {v : V} (ha : a ∈ activeClauses P G v)
      (hv : v ∈ (P c).scope) : Disjoint ((P a).scope.erase v) (P c).scope := by
    refine Finset.disjoint_left.mpr fun k hk hk' => ?_
    have hne : a ≠ c := fun e => hc v (e ▸ ha)
    have hsub : ({v, k} : Finset V) ⊆ (P a).scope ∩ (P c).scope := by
      simp [Finset.insert_subset_iff, active_mem ha |>.1, hv, Finset.mem_of_mem_erase hk, hk']
    have hcard := (Finset.card_le_card hsub).trans (hP.1 a c hne)
    simp [(Finset.mem_erase.mp hk).1.symm] at hcard
  by_cases hGi : i ∈ G <;> by_cases hGj : j ∈ G
  · simp only [seedSupport, ite_eq_left hGi, ite_eq_left hGj]
    refine Finset.disjoint_left.mpr fun k hk hk' => ?_
    obtain ⟨a, ha, hka⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨b, hb, hkb⟩ := Finset.mem_biUnion.mp hk'
    have hac : a ≠ c := fun e => hc i (e ▸ ha)
    have hbc : b ≠ c := fun e => hc j (e ▸ hb)
    have hab : a ≠ b := by
      rintro rfl
      exact hij (Finset.singleton_inj.mp ((mem_active_clauses.mp ha).symm.trans
        (mem_active_clauses.mp hb)))
    have hd := hP.2 a c b hac hbc.symm hab
      ⟨i, Finset.mem_inter.mpr ⟨(active_mem ha).1, hi⟩⟩
      ⟨j, Finset.mem_inter.mpr ⟨hj, (active_mem hb).1⟩⟩
    exact Finset.disjoint_left.mp hd (Finset.mem_of_mem_erase hka)
      (Finset.mem_of_mem_erase hkb)
  · simp only [seedSupport, ite_eq_left hGi, ite_eq_right hGj]
    refine Finset.disjoint_right.mpr fun k hk' hk => ?_
    obtain ⟨a, ha, hka⟩ := Finset.mem_biUnion.mp hk
    exact Finset.disjoint_left.mp (single ha hi) hka (Finset.mem_singleton.mp hk' ▸ hj)
  · simp only [seedSupport, ite_eq_right hGi, ite_eq_left hGj]
    refine Finset.disjoint_left.mpr fun k hk hk' => ?_
    obtain ⟨a, ha, hka⟩ := Finset.mem_biUnion.mp hk'
    exact Finset.disjoint_left.mp (single ha hj) hka (Finset.mem_singleton.mp hk ▸ hi)
  · simpa only [seedSupport, ite_eq_right hGi, ite_eq_right hGj, Finset.disjoint_singleton] using hij

omit [DecidableEq V] in
/-- Fair seed signs have zero mean under the product law. -/
theorem integral_fair_sign (i : V) : (∫ x, bitSign (x i) ∂fairBits V) = 0 := by
  unfold fairBits
  rw [integral_comp_eval (measurable_of_finite bitSign).aestronglyMeasurable]
  rw [integral_bernoulliMeasure]
  norm_num [bitSign]

/-- Balanced threshold means can be chosen simultaneously for all greedy variables. -/
theorem exists_balanced_rounding (P : C → Clause V) (G : Finset V) :
    ∃ center tie : V → ℝ, (∀ j, |tie j| ≤ 1) ∧
      ∀ j, (∫ x, greedyMeans P G center tie x j ∂fairBits V) = 0 := by
  classical
  have h j : ∃ t a : ℝ, |a| ≤ 1 ∧
      (∫ x, centeredSign t a (greedyScore P G j x) ∂fairBits V) = 0 := by
    obtain ⟨t, ht⟩ := exists_median (fairBits V) (greedyScore P G j)
    exact ⟨t, exists_balanced_tie (fairBits V) (greedyScore P G j) ht⟩
  choose center tie ht hb using h
  refine ⟨center, tie, ht, fun j => ?_⟩
  by_cases hj : j ∈ G
  · simpa only [greedyMeans, ite_eq_left hj] using hb j
  · simpa only [greedyMeans, ite_eq_right hj] using integral_fair_sign j

omit [DecidableEq V] in
/-- Local sign means with zero averages and disjoint seed supports preserve the uniform
baseline of every predicate on the scope. -/
private theorem integral_eval_of_disjoint_means (p : Clause V) (A : V → Finset V)
    (r : (V → Bool) → V → ℝ)
    (hd : ∀ i ∈ p.scope, ∀ j ∈ p.scope, i ≠ j → Disjoint (A i) (A j))
    (hr : ∀ i ∈ p.scope, ∀ x y, (∀ k ∈ A i, x k = y k) → r x i = r y i)
    (hb : ∀ i ∈ p.scope, (∫ x, r x i ∂fairBits V) = 0) :
    (∫ x, p.eval (r x) ∂fairBits V) = p.coeff ∅ := by
  classical
  unfold Clause.eval
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite), Finset.sum_eq_single ∅]
  · simp
  · intro S hS hne
    have hsub := Finset.mem_powerset.mp hS
    rw [integral_const_mul]
    have hprod :
        (∫ x, ∏ i ∈ S, r x i ∂fairBits V) = ∏ i ∈ S, ∫ x, r x i ∂fairBits V :=
      integral_prod_of_disjoint_support _ S A (fun i x => r x i)
        (fun i hi j hj => hd i (hsub hi) j (hsub hj)) (fun i hi => hr i (hsub hi))
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    rw [hprod, Finset.prod_eq_zero hi (hb i (hsub hi)), mul_zero]
  · simp

/-- An inactive clause has zero expected centered contribution under the balanced rule. -/
theorem integral_inactive_clause {P : C → Clause V} (hP : TriangleFree P)
    {G : Finset V} {c : C} (hc : ∀ j, c ∉ activeClauses P G j) (center tie : V → ℝ)
    (hb : ∀ j, (∫ x, greedyMeans P G center tie x j ∂fairBits V) = 0) :
    (∫ x, (P c).eval (greedyMeans P G center tie x) ∂fairBits V) = (P c).coeff ∅ :=
  integral_eval_of_disjoint_means (P c) (seedSupport P G) (greedyMeans P G center tie)
    (fun _ hi _ hj => disjoint_seed_support_of_inactive hP hc hi hj)
    (fun j _ _ _ => greedy_means_congr P G center tie j) (fun j _ => hb j)

/-- Every prescribed sign pattern on an inactive scope has probability `(1/2)^arity`.
The product inside the integral is the probability of that pattern conditional on the seed. -/
theorem inactive_pattern_prob {P : C → Clause V} (hP : TriangleFree P)
    {G : Finset V} {c : C} (hc : ∀ j, c ∉ activeClauses P G j) (center tie : V → ℝ)
    (hb : ∀ j, (∫ x, greedyMeans P G center tie x j ∂fairBits V) = 0) (y : V → Bool) :
    (∫ x, ∏ j ∈ (P c).scope,
      (1 + bitSign (y j) * greedyMeans P G center tie x j) / 2 ∂fairBits V) =
      (1 / 2 : ℝ) ^ (P c).scope.card := by
  rw [show (∫ x, ∏ j ∈ (P c).scope,
      (1 + bitSign (y j) * greedyMeans P G center tie x j) / 2 ∂fairBits V) =
      ∏ j ∈ (P c).scope,
        ∫ x, (1 + bitSign (y j) * greedyMeans P G center tie x j) / 2 ∂fairBits V from
    integral_prod_of_disjoint_support _ _ (seedSupport P G) _
      (fun _ hi _ hj => disjoint_seed_support_of_inactive hP hc hi hj)
      (fun j _ _ _ h => by rw [greedy_means_congr P G center tie j h])]
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro j _
  simp only [div_eq_mul_inv, integral_mul_const, integral_add Integrable.of_finite Integrable.of_finite,
    integral_const, probReal_univ, one_smul, integral_const_mul, hb, mul_zero, add_zero, one_mul]

/-- For an active clause the baseline-subtracted expected value is its derivative
correlated with the greedy output sign. -/
theorem integral_active_clause (P : C → Clause V) {G : Finset V} {c : C} {j : V}
    (hc : c ∈ activeClauses P G j) (center tie : V → ℝ) :
    (∫ x, (P c).eval (greedyMeans P G center tie x) - (P c).coeff ∅ ∂fairBits V) =
      ∫ x, centeredSign (center j) (tie j) (greedyScore P G j x) *
        (P c).derivative j (fun i => bitSign (x i)) ∂fairBits V := by
  let r₀ (x : V → Bool) (i : V) := if i ∈ G then 0 else bitSign (x i)
  have hj := (active_mem hc).2
  have hF (i : V) (hi : i ∈ (P c).scope.erase j) : i ∉ G := by
    intro hiG
    have hi' := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hi, hiG⟩
    rw [mem_active_clauses.mp hc] at hi'
    exact (Finset.mem_erase.mp hi).1 (Finset.mem_singleton.mp hi')
  have hbase : (∫ x, (P c).eval (r₀ x) ∂fairBits V) = (P c).coeff ∅ := by
    apply integral_eval_of_disjoint_means _ (fun i => {i})
    · intro i _ j _ hij
      exact Finset.disjoint_singleton.mpr hij
    · intro i _ x y h
      simp [r₀, h i (Finset.mem_singleton_self i)]
    · intro i _
      by_cases hi : i ∈ G
      · simp [r₀, hi]
      · simpa [r₀, hi] using integral_fair_sign i
  have heq (x : V → Bool) :
      (P c).eval (greedyMeans P G center tie x) - (P c).eval (r₀ x) =
        centeredSign (center j) (tie j) (greedyScore P G j x) *
          (P c).derivative j (fun i => bitSign (x i)) := by
    rw [Clause.eval_sub_eq_mul_derivative _ j (x := r₀ x)
      (y := greedyMeans P G center tie x) (fun i hi => by simp [r₀, greedyMeans, hF i hi])]
    rw [Clause.derivative_congr _ j (x := r₀ x) (y := fun i => bitSign (x i))
      (fun i hi => by simp [r₀, hF i hi])]
    simp [r₀, greedyMeans, hj]
  simp_rw [← heq]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, hbase]
  simp

/-- The conditional mean advantage per clause, averaged over fixed seed bits. The
multilinear evaluation integrates out the independent output coins. -/
def expectedAdvantage (P : C → Clause V) (G : Finset V) (center tie : V → ℝ) : ℝ :=
  (∑ c, ∫ x, (P c).eval (greedyMeans P G center tie x) - (P c).coeff ∅ ∂fairBits V) /
    Fintype.card C

/-- The conditional Bernoulli law followed by averaging over fair seeds realizes the
normalized expected advantage. -/
theorem expected_advantage_eq_integral_rounding (P : C → Clause V) (G : Finset V)
    (center tie : V → ℝ) (ht : ∀ j, |tie j| ≤ 1) :
    expectedAdvantage P G center tie =
      (∑ c, ∫ x, ∫ y, (P c).eval (fun i => bitSign (y i)) - (P c).coeff ∅
        ∂roundingLaw (greedyMeans P G center tie x)
          (abs_greedy_means_le_one P G center tie ht x) ∂fairBits V) / Fintype.card C := by
  simp_rw [Clause.integral_eval_greedy_rounding]
  rfl

/-- For a fixed partition, the expected normalized advantage is exactly the sum of the
score deviations from the balanced centers, divided by the number of clauses. -/
theorem expected_advantage_eq (P : C → Clause V) (hP : TriangleFree P)
    (G : Finset V) (center tie : V → ℝ)
    (hb : ∀ j, (∫ x, greedyMeans P G center tie x j ∂fairBits V) = 0) :
    expectedAdvantage P G center tie =
      (∑ j ∈ G, ∫ x, |greedyScore P G j x - center j| ∂fairBits V) / Fintype.card C := by
  classical
  let gain (c : C) := ∫ x, (P c).eval (greedyMeans P G center tie x) - (P c).coeff ∅ ∂fairBits V
  have hg (c : C) : gain c = ∑ j ∈ G, if c ∈ activeClauses P G j then gain c else 0 := by
    by_cases hc : ∃ j, c ∈ activeClauses P G j
    · obtain ⟨j, hj⟩ := hc
      rw [Finset.sum_eq_single_of_mem j (active_mem hj).2]
      · simp [hj]
      · intro i _ hne
        refine ite_eq_right fun hi => hne ?_
        exact Finset.singleton_inj.mp ((mem_active_clauses.mp hi).symm.trans
          (mem_active_clauses.mp hj))
    · push Not at hc
      simp only [hc, ite_false, Finset.sum_const_zero]
      dsimp only [gain]
      rw [integral_sub Integrable.of_finite Integrable.of_finite,
        integral_inactive_clause hP hc center tie hb]
      simp
  unfold expectedAdvantage
  congr 1
  change (∑ c, gain c) = _
  calc
    _ = ∑ c, ∑ j ∈ G, if c ∈ activeClauses P G j then gain c else 0 :=
      Finset.sum_congr rfl fun c _ => hg c
    _ = ∑ j ∈ G, ∑ c ∈ activeClauses P G j, gain c := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      congr 1
      ext c
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      calc
        _ = ∫ x, centeredSign (center j) (tie j) (greedyScore P G j x) *
            greedyScore P G j x ∂fairBits V := by
          simp only [greedyScore, Finset.mul_sum, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
          exact Finset.sum_congr rfl fun c hc => integral_active_clause P hc center tie
        _ = _ := integral_centered_sign_mul _ _ _ _
          (by simpa only [greedyMeans, ite_eq_left hj] using hb j)

/-- The greedy set obtained by independently sending each variable to the greedy part
when its partition bit is true. -/
def greedyPart (b : V → Bool) : Finset V :=
  Finset.univ.filter fun j => b j = true

/-- The randomized partition gain is the expected sum of median deviations. The centers
and tie means can depend on the partition and are selected before sampling the fixed bits. -/
theorem integral_random_partition_advantage (P : C → Clause V) (hP : TriangleFree P)
    (center tie : Finset V → V → ℝ)
    (hb : ∀ G j, (∫ x, greedyMeans P G (center G) (tie G) x j ∂fairBits V) = 0) :
    (∫ b, expectedAdvantage P (greedyPart b) (center (greedyPart b)) (tie (greedyPart b))
      ∂fairBits V) =
    ∫ b, (∑ j ∈ greedyPart b, ∫ x, |greedyScore P (greedyPart b) j x - center (greedyPart b) j|
      ∂fairBits V) / Fintype.card C ∂fairBits V := by
  simp_rw [expected_advantage_eq P hP _ _ _ (hb _)]

/-- Common second- and fourth-moment bounds yield a sum-of-scales lower bound over
independent fair partitions. The scale can vary among partitions and greedy variables.
The factor in the lower bound is uniform and zero scales need no moment hypothesis. -/
theorem integral_random_partition_lower_bound (P : C → Clause V) (hP : TriangleFree P)
    (center tie scale : Finset V → V → ℝ)
    (hb : ∀ G j, (∫ x, greedyMeans P G (center G) (tie G) x j ∂fairBits V) = 0)
    {M : ℝ} (hM : 1 ≤ M) (hs : ∀ G j, 0 ≤ scale G j)
    (hmom : ∀ G j, j ∈ G → 0 < scale G j →
      scale G j ^ 2 ≤ ∫ x, (greedyScore P G j x - center G j) ^ 2 ∂fairBits V)
    (hfour : ∀ G j, j ∈ G → 0 < scale G j →
      (∫ x, (greedyScore P G j x - center G j) ^ 4 ∂fairBits V) ≤ M * scale G j ^ 4) :
    (∫ b, (∑ j ∈ greedyPart b, scale (greedyPart b) j / (4 * M)) /
      Fintype.card C ∂fairBits V) ≤
    ∫ b, expectedAdvantage P (greedyPart b) (center (greedyPart b)) (tie (greedyPart b))
      ∂fairBits V := by
  rw [integral_random_partition_advantage P hP center tie hb]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro b
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro j hj
  rcases (hs (greedyPart b) j).eq_or_lt with hz | hp
  · rw [← hz, zero_div]
    exact integral_nonneg fun _ => abs_nonneg _
  · exact scale_div_le_integral_abs_of_moments _ _ hp hM
      (hmom _ _ hj hp) (hfour _ _ hj hp)

end Qatlib.Concepts.CspApprox.PartitionGreedy
