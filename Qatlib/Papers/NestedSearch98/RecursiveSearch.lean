/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constraint trees and recursive amplitude amplification

[CerfGroverWilliams1998NestedSearch], Sections II and IV and Appendix A, in
[arXiv:quant-ph/9806078v1](https://arxiv.org/abs/quant-ph/9806078v1).

Local constraints become testable when their entire scope has been assigned.
At a cut, the marked component of the prefix state is uniform on admissible
prefixes. Descendant searches act within disjoint prefix sectors, so the
probabilities add across sectors. The outer reflection amplifies the
resulting marked mass. The count includes forward and inverse preparations,
and one target phase query per outer round.
-/

@[expose] public section

namespace Qatlib.Papers.NestedSearch98

open scoped BigOperators

/-- A local constraint on a selected set of variable indices. -/
structure LocalConstraint (alphabet total : ℕ) where
  scope : Finset (Fin total)
  accepts : (scope → Fin alphabet) → Prop

/-- Partial assignments at a fixed depth in the variable ordering. -/
abbrev Assignment (alphabet depth : ℕ) := Fin depth → Fin alphabet

/-- Restrict an assignment to an earlier depth. -/
def truncate {alphabet depth cut : ℕ} (h : cut ≤ depth)
    (x : Assignment alphabet depth) : Assignment alphabet cut :=
  fun j => x (Fin.castLE h j)

/-- Every constraint whose scope lies within the prefix is satisfied. -/
def Admissible {alphabet total depth : ℕ} (constraints : List (LocalConstraint alphabet total))
    (x : Assignment alphabet depth) : Prop :=
  ∀ c ∈ constraints, ∀ h : ∀ j ∈ c.scope, j.val < depth,
    c.accepts (fun j => x ⟨j.val.val, h j.val j.property⟩)

/-- Pruning a violated prefix also prunes all of its descendants. -/
theorem admissible_truncate {alphabet total depth cut : ℕ}
    {constraints : List (LocalConstraint alphabet total)} {x : Assignment alphabet depth}
    (h : cut ≤ depth) (hx : Admissible constraints x) : Admissible constraints (truncate h x) := by
  intro c hc hs
  exact hx c hc (fun j hj => lt_of_lt_of_le (hs j hj) h)

/-- The number of nodes at a depth before applying the constraints. -/
theorem assignment_card (alphabet depth : ℕ) :
    Fintype.card (Assignment alphabet depth) = alphabet ^ depth := by
  simp [Assignment]

/-- Enumerate the prefixes that satisfy their testable local constraints. -/
noncomputable def goodPrefixes {alphabet total : ℕ}
    (constraints : List (LocalConstraint alphabet total)) (depth : ℕ) :
    Finset (Assignment alphabet depth) := by
  classical
  exact Finset.univ.filter (fun x => Admissible constraints x)

/-- Membership in the enumerated prefix set is exactly local consistency. -/
theorem mem_good_prefixes {alphabet total depth : ℕ}
    {constraints : List (LocalConstraint alphabet total)} {x : Assignment alphabet depth} :
    x ∈ goodPrefixes constraints depth ↔ Admissible constraints x := by
  classical
  simp [goodPrefixes]

/-- Count the prefixes that satisfy their testable local constraints. -/
noncomputable def goodCount {alphabet total : ℕ}
    (constraints : List (LocalConstraint alphabet total)) (depth : ℕ) : ℕ :=
  (goodPrefixes constraints depth).card

/-- The number of admissible prefixes is bounded by the width of the full tree. -/
theorem good_count_le {alphabet total : ℕ} (constraints : List (LocalConstraint alphabet total))
    (depth : ℕ) : goodCount constraints depth ≤ alphabet ^ depth := by
  classical
  rw [goodCount, goodPrefixes, ← assignment_card]
  exact Finset.card_filter_le _ _

/-- Admissible prefixes that actually extend to a full solution. -/
noncomputable def livePrefixes {alphabet total cut : ℕ}
    (constraints : List (LocalConstraint alphabet total)) (h : cut ≤ total) :
    Finset (Assignment alphabet cut) := by
  classical
  exact (goodPrefixes constraints total).image (truncate h)

/-- Every solution has an admissible prefix at the cut. -/
theorem live_prefixes_subset {alphabet total cut : ℕ}
    (constraints : List (LocalConstraint alphabet total)) (h : cut ≤ total) :
    livePrefixes constraints h ⊆ goodPrefixes constraints cut := by
  classical
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact mem_good_prefixes.mpr (admissible_truncate h (mem_good_prefixes.mp hy))

/-- With at most one solution per prefix, the number of live prefixes equals the solution count. -/
theorem live_prefixes_card_of_injective {alphabet total cut : ℕ}
    (constraints : List (LocalConstraint alphabet total)) (h : cut ≤ total)
    (hinj : Set.InjOn (truncate h) (↑(goodPrefixes constraints total) : Set (Assignment alphabet total))) :
    (livePrefixes constraints h).card = goodCount constraints total := by
  classical
  exact Finset.card_image_of_injOn hinj

/-- Number of full solutions that truncate to a given prefix. -/
noncomputable def solutionFiberSize {alphabet total cut : ℕ}
    (constraints : List (LocalConstraint alphabet total)) (h : cut ≤ total)
    (x : Assignment alphabet cut) : ℕ := by
  classical
  exact ((goodPrefixes constraints total).filter fun y => truncate h y = x).card

/-- The admissible prefixes account for every full solution exactly once, including
prefixes with no full solutions and prefixes with several. -/
theorem solution_fiber_sizes_sum {alphabet total cut : ℕ}
    (constraints : List (LocalConstraint alphabet total)) (h : cut ≤ total) :
    ∑ x ∈ goodPrefixes constraints cut, solutionFiberSize constraints h x =
      goodCount constraints total := by
  classical
  unfold solutionFiberSize goodCount
  exact (Finset.card_eq_sum_card_fiberwise (f := truncate h) fun _ hy =>
    mem_good_prefixes.mpr (admissible_truncate h (mem_good_prefixes.mp hy))).symm

/-- Flip the marked coordinate, then reflect about the preparation vector. -/
noncomputable def reflectionStep (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  let overlap := Real.cos θ * v.1 - Real.sin θ * v.2
  (2 * Real.cos θ * overlap - v.1, 2 * Real.sin θ * overlap + v.2)

/-- The two coordinates are the amplitudes along the unmarked and marked directions. -/
noncomputable def searchState (θ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (Real.cos θ, Real.sin θ)
  | n + 1 => reflectionStep θ (searchState θ n)

/-- Each pair of reflections increases the angle of the preparation by twice its initial angle. -/
theorem search_state_eq (θ : ℝ) (n : ℕ) :
    searchState θ n =
      (Real.cos ((2 * (n : ℝ) + 1) * θ), Real.sin ((2 * (n : ℝ) + 1) * θ)) := by
  induction n with
  | zero => simp [searchState]
  | succ n ih =>
    let φ := (2 * (n : ℝ) + 1) * θ
    have hangle : (2 * ((n + 1 : ℕ) : ℝ) + 1) * θ = φ + 2 * θ := by
      push_cast
      dsimp [φ]
      ring
    rw [searchState, ih, hangle]
    change reflectionStep θ (Real.cos φ, Real.sin φ) = _
    ext <;> dsimp [reflectionStep]
    · rw [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
      ring
    · rw [Real.sin_add, Real.sin_two_mul, Real.cos_two_mul_eq_one_sub]
      ring

/-- The marked probability after applying the two reflections repeatedly. -/
noncomputable def amplifiedMass (p : ℝ) (rounds : ℕ) : ℝ :=
  ((searchState (Real.arcsin (Real.sqrt p)) rounds).2) ^ 2

/-- The marked probability follows the exact double-reflection rotation law. -/
theorem amplified_mass_eq (p : ℝ) (rounds : ℕ) :
    amplifiedMass p rounds =
      Real.sin ((2 * (rounds : ℝ) + 1) * Real.arcsin (Real.sqrt p)) ^ 2 := by
  rw [amplifiedMass, search_state_eq]

/-- Taking no amplification rounds leaves a valid input probability unchanged. -/
theorem amplified_mass_zero {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) : amplifiedMass p 0 = p := by
  rw [amplified_mass_eq]
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
  have hs : Real.sqrt p ≤ 1 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hp₁⟩)
  rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) hs, Real.sq_sqrt hp]

/-- The marked population produced by the normalized rotation is a probability. -/
theorem amplified_mass_bounds (p : ℝ) (rounds : ℕ) :
    0 ≤ amplifiedMass p rounds ∧ amplifiedMass p rounds ≤ 1 := by
  rw [amplified_mass_eq]
  constructor
  · positivity
  · linarith [Real.sin_sq_add_cos_sq
        ((2 * (rounds : ℝ) + 1) * Real.arcsin (Real.sqrt p)),
      sq_nonneg (Real.cos ((2 * (rounds : ℝ) + 1) * Real.arcsin (Real.sqrt p)))]

/-- A descendant preparation acting within each of the admissible prefix sectors. -/
noncomputable def preparedMass {α : Type*} (prefixes : Finset α) (prefixMass : ℝ)
    (descendantMass : α → ℝ) : ℝ :=
  ∑ c ∈ prefixes, prefixMass / prefixes.card * descendantMass c

/-- If every live prefix has the same descendant success, its contribution is weighted by the
fraction of live admissible prefixes. This includes the paper's zero-or-one target per sector. -/
theorem prepared_mass_of_equal_fibers {α : Type*} [DecidableEq α]
    (prefixes live : Finset α) (hLive : live ⊆ prefixes) (prefixMass descendantMass : ℝ) :
    preparedMass prefixes prefixMass (fun c => if c ∈ live then descendantMass else 0) =
      prefixMass * ((live.card : ℝ) / prefixes.card) * descendantMass := by
  classical
  rw [preparedMass]
  calc
    (∑ c ∈ prefixes, prefixMass / ↑prefixes.card * (if c ∈ live then descendantMass else 0)) =
        ∑ c ∈ prefixes, if c ∈ live then prefixMass / ↑prefixes.card * descendantMass else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      split_ifs <;> simp
    _ = (live.card : ℝ) * (prefixMass / prefixes.card * descendantMass) := by
      rw [← Finset.sum_filter]
      have hf : prefixes.filter (· ∈ live) = live := by
        ext c
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun h => ⟨hLive h, h⟩⟩
      rw [hf]
      simp
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- If each full solution in a prefix sector contributes the same marked mass,
the resulting prepared mass depends on the total number of solutions, without
requiring that each prefix have at most one completion. -/
theorem csp_prepared_mass_of_uniform_solutions {alphabet total cut : ℕ}
    (constraints : List (LocalConstraint alphabet total)) (h : cut ≤ total)
    (prefixMass perSolution : ℝ) :
    preparedMass (goodPrefixes constraints cut) prefixMass
        (fun x => (solutionFiberSize constraints h x : ℝ) * perSolution) =
      prefixMass * ((goodCount constraints total : ℝ) / goodCount constraints cut) * perSolution := by
  have hsum : (∑ x ∈ goodPrefixes constraints cut, (solutionFiberSize constraints h x : ℝ)) =
      (goodCount constraints total : ℝ) := by
    exact_mod_cast solution_fiber_sizes_sum constraints h
  unfold preparedMass
  calc
    _ = prefixMass / (goodCount constraints cut : ℝ) *
        (∑ x ∈ goodPrefixes constraints cut, (solutionFiberSize constraints h x : ℝ)) *
        perSolution := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by unfold goodCount; ring
    _ = _ := by rw [hsum]; simp only [div_eq_mul_inv]; ring

/-- An extension costs the indicated phase queries. The conditional mass is the average
success inside the admissible-prefix sectors. -/
structure Cut where
  conditionalMass : ℝ
  extensionQueries : ℕ
  outerRounds : ℕ

/-- Start with one preparation and pay for its forward and inverse use plus one marked phase
query in every amplification round. -/
def amplificationQueries (preparation rounds : ℕ) : ℕ :=
  preparation + rounds * (2 * preparation + 1)

/-- Amplification uses an odd number of calls to the preparation and its inverse. -/
theorem amplification_queries_eq (preparation rounds : ℕ) :
    amplificationQueries preparation rounds = (2 * rounds + 1) * preparation + rounds := by
  unfold amplificationQueries
  ring

/-- Apply the chain of cuts in order, starting from the innermost search's marked mass. -/
noncomputable def nestedMass (initial : ℝ) (cut : ℕ → Cut) : ℕ → ℝ
  | 0 => initial
  | n + 1 => amplifiedMass (nestedMass initial cut n * (cut n).conditionalMass) (cut n).outerRounds

/-- Count the queries when the previous search and an extension form the next preparation. -/
def nestedQueries (initial : ℕ) (cut : ℕ → Cut) : ℕ → ℕ
  | 0 => initial
  | n + 1 => amplificationQueries (nestedQueries initial cut n + (cut n).extensionQueries)
      (cut n).outerRounds

/-- One cut uses the conditional live-prefix fraction before the final rotation. -/
theorem single_cut_mass {α : Type*} [DecidableEq α] (prefixes live : Finset α)
    (hLive : live ⊆ prefixes) (prefixMass descendantMass : ℝ) (rounds : ℕ) :
    amplifiedMass
        (preparedMass prefixes prefixMass (fun c => if c ∈ live then descendantMass else 0)) rounds =
      amplifiedMass (prefixMass * ((live.card : ℝ) / prefixes.card) * descendantMass) rounds := by
  rw [prepared_mass_of_equal_fibers prefixes live hLive]

/-- For the CSP cut with zero or one solution per sector, the outer rotation sees the ratio
of all solutions to all admissible prefixes. -/
theorem csp_cut_mass {alphabet total cut : ℕ}
    (constraints : List (LocalConstraint alphabet total)) (h : cut ≤ total)
    (hinj : Set.InjOn (truncate h) (↑(goodPrefixes constraints total) : Set (Assignment alphabet total)))
    (prefixMass descendantMass : ℝ) (rounds : ℕ) :
    amplifiedMass (preparedMass (goodPrefixes constraints cut) prefixMass
        (fun c => if c ∈ livePrefixes constraints h then descendantMass else 0)) rounds =
      amplifiedMass (prefixMass *
        ((goodCount constraints total : ℝ) / goodCount constraints cut) * descendantMass)
        rounds := by
  classical
  simp only [single_cut_mass _ _ (live_prefixes_subset constraints h),
    live_prefixes_card_of_injective constraints h hinj, goodCount]

/-- The marked probability at each cut comes from the previous probability, the conditional
descendant mass, and the new amplification rounds. -/
theorem nested_mass_succ (initial : ℝ) (cut : ℕ → Cut) (n : ℕ) :
    nestedMass initial cut (n + 1) =
      Real.sin ((2 * ((cut n).outerRounds : ℝ) + 1) *
        Real.arcsin (Real.sqrt (nestedMass initial cut n * (cut n).conditionalMass))) ^ 2 := by
  rw [nestedMass, amplified_mass_eq]

/-- The cost of a new cut depends on the previous level through its preparation query count. -/
theorem nested_queries_succ (initial : ℕ) (cut : ℕ → Cut) (n : ℕ) :
    nestedQueries initial cut (n + 1) =
      (2 * (cut n).outerRounds + 1) * (nestedQueries initial cut n + (cut n).extensionQueries) +
        (cut n).outerRounds := by
  rw [nestedQueries, amplification_queries_eq]

/-- Queries to prepare the initial state, extend a cut, or flip a target phase at a cut.
An inverse preparation traverses the same query kinds in reverse order. -/
inductive PhaseQuery where
  | initial
  | extension (level : ℕ)
  | target (level : ℕ)

/-- The ordered query trace of a nested reflection schedule. Each outer round flips
the target, runs the inverse preparation and then runs the forward preparation.
Query-free gates are suppressed, and the phase queries are self-inverse. -/
def nestedPhaseTrace (initial : ℕ) (cut : ℕ → Cut) : ℕ → List PhaseQuery
  | 0 => List.replicate initial .initial
  | level + 1 =>
      let preparation := nestedPhaseTrace initial cut level ++
        List.replicate (cut level).extensionQueries (.extension level)
      preparation ++
        (List.replicate (cut level).outerRounds
          (.target level :: (preparation.reverse ++ preparation))).flatten

private theorem replicate_flatten_length {α : Type*} (n : ℕ) (word : List α) :
    (List.replicate n word).flatten.length = n * word.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- The forward and inverse calls charged by the recurrence are the lengths of
the phase-query words in the corresponding reflection schedule. -/
theorem nested_phase_trace_length (initial : ℕ) (cut : ℕ → Cut) (levels : ℕ) :
    (nestedPhaseTrace initial cut levels).length = nestedQueries initial cut levels := by
  induction levels with
  | zero => simp [nestedPhaseTrace, nestedQueries]
  | succ level ih =>
      simp only [nestedPhaseTrace, nestedQueries, amplificationQueries, List.length_append,
        List.length_replicate, replicate_flatten_length, List.length_cons, List.length_reverse, ih]
      ring

/-- Execute each cut in the two-dimensional reflection model, multiplying the previous
marked mass by the supplied conditional descendant mass to prepare the next cut. -/
noncomputable def nestedReflectionState (initial : ℝ) (cut : ℕ → Cut) : ℕ → ℝ × ℝ
  | 0 => (Real.sqrt (1 - initial), Real.sqrt initial)
  | level + 1 =>
      searchState
        (Real.arcsin (Real.sqrt ((nestedReflectionState initial cut level).2 ^ 2 *
          (cut level).conditionalMass))) (cut level).outerRounds

/-- The executed reflections have the predicted marked mass, and their phase-query
trace has the predicted total charge. Both use the same cut and round schedule. -/
theorem nested_reflection_execution {initial : ℝ} (hinitial : 0 ≤ initial)
    (initialQueries : ℕ) (cut : ℕ → Cut) (levels : ℕ) :
    (nestedReflectionState initial cut levels).2 ^ 2 = nestedMass initial cut levels ∧
      (nestedPhaseTrace initialQueries cut levels).length =
        nestedQueries initialQueries cut levels := by
  refine ⟨?_, nested_phase_trace_length initialQueries cut levels⟩
  induction levels with
  | zero => exact Real.sq_sqrt hinitial
  | succ level ih =>
      simp only [nestedReflectionState, nestedMass, amplifiedMass, ih]

/-- A valid initial mass and each completed rotation give marked masses in the unit interval. -/
theorem nested_mass_bounds {initial : ℝ} (hinitial : 0 ≤ initial ∧ initial ≤ 1)
    (cut : ℕ → Cut) (levels : ℕ) :
    0 ≤ nestedMass initial cut levels ∧ nestedMass initial cut levels ≤ 1 := by
  cases levels with
  | zero => exact hinitial
  | succ level => exact amplified_mass_bounds _ _

/-- The mass entering a cut is a probability if its conditional descendant mass is. -/
theorem nested_prepared_mass_bounds {initial : ℝ} (hinitial : 0 ≤ initial ∧ initial ≤ 1)
    (cut : ℕ → Cut) (level : ℕ)
    (hconditional : 0 ≤ (cut level).conditionalMass ∧ (cut level).conditionalMass ≤ 1) :
    0 ≤ nestedMass initial cut level * (cut level).conditionalMass ∧
      nestedMass initial cut level * (cut level).conditionalMass ≤ 1 := by
  obtain ⟨hn, hn₁⟩ := nested_mass_bounds hinitial cut level
  refine ⟨mul_nonneg hn hconditional.1, ?_⟩
  calc
    _ ≤ 1 * (cut level).conditionalMass := mul_le_mul_of_nonneg_right hn₁ hconditional.1
    _ ≤ 1 := by simpa only [one_mul] using hconditional.2

/-- Exact algebra for the square-root cost proxy in [CerfGroverWilliams1998NestedSearch],
Eq. (34). The cut has positive admissible and target counts. -/
theorem single_cut_scale {prefixWidth admissible extensionWidth targets : ℝ}
    (hPrefix : 0 ≤ prefixWidth) (hAdmissible : 0 < admissible) (hTargets : 0 < targets) :
    Real.sqrt (admissible / targets) *
        (Real.sqrt (prefixWidth / admissible) + Real.sqrt extensionWidth) =
      (Real.sqrt prefixWidth + Real.sqrt (admissible * extensionWidth)) / Real.sqrt targets := by
  rw [Real.sqrt_div hAdmissible.le, Real.sqrt_div hPrefix, Real.sqrt_mul hAdmissible.le]
  field_simp [Real.sqrt_ne_zero'.mpr hAdmissible, Real.sqrt_ne_zero'.mpr hTargets]

/-- At a further cut the earlier search contributes its supplied preparation cost.
This is the square-root rescaling in [CerfGroverWilliams1998NestedSearch], Eq. (45). -/
theorem recursive_cut_scale {admissible extensionWidth targets previousCost : ℝ}
    (hAdmissible : 0 ≤ admissible) :
    Real.sqrt (admissible / targets) * (previousCost + Real.sqrt extensionWidth) =
      (Real.sqrt admissible * previousCost + Real.sqrt (admissible * extensionWidth)) /
        Real.sqrt targets := by
  rw [Real.sqrt_div hAdmissible, Real.sqrt_mul hAdmissible]
  simp only [div_eq_mul_inv]
  ring

/-- A supplied finite-ensemble concentration estimate for the counts at selected cuts.
All cut counts must lie in their respective intervals on the same event. -/
def CountsConcentrated {Ω : Type*} [Fintype Ω] (counts : Ω → ℕ → ℕ) (cuts : Finset ℕ)
    (lower upper : ℕ → ℕ) (failure : ℝ) : Prop := by
  classical
  exact 1 - failure ≤
    ((Finset.univ.filter (fun x : Ω => ∀ i ∈ cuts, lower i ≤ counts x i ∧ counts x i ≤ upper i)).card :
      ℝ) / Fintype.card Ω

/-- Every instance-wise guarantee on the joint count event holds on at least its mass.
The finite instance ensemble is supplied independently of the rotation and query recurrences. -/
theorem guarantee_of_counts_concentrated {Ω : Type*} [Fintype Ω]
    (counts : Ω → ℕ → ℕ) (cuts : Finset ℕ) (lower upper : ℕ → ℕ) (failure : ℝ)
    (h : CountsConcentrated counts cuts lower upper failure) (good : Ω → Prop)
    [DecidablePred good] (hg : ∀ x, (∀ i ∈ cuts, lower i ≤ counts x i ∧ counts x i ≤ upper i) → good x) :
    1 - failure ≤ ((Finset.univ.filter good).card : ℝ) / Fintype.card Ω := by
  classical
  unfold CountsConcentrated at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Finset.card_le_card (fun x hx => Finset.mem_filter.mpr
    ⟨Finset.mem_univ x, hg x (Finset.mem_filter.mp hx).2⟩)

end Qatlib.Papers.NestedSearch98
