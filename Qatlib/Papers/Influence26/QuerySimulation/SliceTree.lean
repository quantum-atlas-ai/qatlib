/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Papers.AADistrib26.MainResults.DecisionTreeDerandomization
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.DistributionAA.CubeMvPolynomial
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.DistributionAA.CubeProductSliceCloseness
import Mathlib.Tactic

/-! # Transferring a bounded real-output estimator to a fixed-weight slice

The squared prediction loss is polynomial even though the absolute prediction loss need
not be. For small cubes the alternative estimator queries all bits exactly. For large
cubes the original tree and its depth are unchanged.
-/

@[expose] public section
open Qatlib.Papers.AADistrib26
open Qatlib.Concepts.ProbabilityCore.DistributionAA
open scoped BigOperators
noncomputable section
namespace Qatlib.Papers.Influence26.DistributionSimulation

variable {n : ℕ}
/-- Increasing the degree bound preserves a multilinear representation. -/
private theorem enlarge_degree {a b : ℕ} {f : (Fin n → Bool) → ℝ}
    (h : CubeDegreeLE a f) (hab : a ≤ b) : CubeDegreeLE b f := by
  obtain ⟨c,hc,hf⟩ := h
  exact ⟨c, fun S hS => hc S (lt_of_le_of_lt hab hS), hf⟩

/-- A deterministic bit-query tree computes a multilinear polynomial of degree at most
its worst-case number of queries, including when coordinates repeat. -/
theorem response_tree_degree (t : ResponseTree n Bool) :
    CubeDegreeLE t.depth (fun x => t.eval x) := by
  classical
  induction t with
  | leaf c => exact cube_degree_const n 0 c
  | query i next ih =>
    let m := Finset.univ.sup (fun b => (next b).depth)
    let y := fun x : Fin n → Bool => if x i then (1 : ℝ) else 0
    let u := fun x : Fin n → Bool => (next true).eval x
    let v := fun x : Fin n → Bool => (next false).eval x
    have deg (b : Bool) : CubeDegreeLE m (fun x => (next b).eval x) :=
      enlarge_degree (ih b) (Finset.le_sup (f := fun c => (next c).depth) (Finset.mem_univ b))
    have dy : CubeDegreeLE 1 y := by
      simpa [y] using cube_degree_of_mv_polynomial
        (n := n) (d := 1) (MvPolynomial.X i) (by simp)
    have dd : CubeDegreeLE m (fun x => u x-v x) := cube_degree_sub (deg true) (deg false)
    have dm := cube_degree_mul dy dd
    have ds := cube_degree_add (enlarge_degree (deg false) (show m ≤ 1 + m by omega)) dm
    have eqn : (fun x => (ResponseTree.query i next).eval x) =
        (fun x => v x + y x * (u x - v x)) := by
      funext x
      cases e : x i <;> simp [ResponseTree.eval,y,u,v,e]
    rw [eqn]
    exact ds

/-- Query a list of coordinates, then return the value of the target at the updated assignment. -/
def readCoordinates (f : (Fin n → Bool) → ℝ) :
    List (Fin n) → (Fin n → Bool) → ResponseTree n Bool
  | [], a => .leaf (f a)
  | i :: is, a => .query i (fun b => readCoordinates f is (Function.update a i b))

/-- Reading the listed coordinates costs at most one query per entry. -/
theorem read_coordinates_depth (f : (Fin n → Bool) → ℝ) (l : List (Fin n))
    (a : Fin n → Bool) : (readCoordinates f l a).depth ≤ l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons i is ih =>
    simp only [readCoordinates, ResponseTree.depth, List.length_cons]
    rw [Nat.add_comm 1]
    exact Nat.add_le_add_right (Finset.sup_le fun b _ => ih (Function.update a i b)) 1

/-- Reading all as-yet-unknown coordinates recovers the target exactly. -/
theorem read_coordinates_eval (f : (Fin n → Bool) → ℝ) (l : List (Fin n))
    (a x : Fin n → Bool) (h : ∀ i, i ∉ l → a i = x i) :
    (readCoordinates f l a).eval x = f x := by
  induction l generalizing a with
  | nil =>
    exact congrArg f (funext fun i => h i (by simp))
  | cons i is ih =>
    change (readCoordinates f is (Function.update a i (x i))).eval x = f x
    apply ih
    intro j hj
    by_cases e : j = i
    · subst j; simp
    · rw [Function.update_of_ne e]
      exact h j (by simp [e,hj])

/-- There is a deterministic depth-at-most-n real-output tree evaluating any target exactly. -/
theorem exists_exact_response_tree (f : (Fin n → Bool) → ℝ) :
    ∃ t : ResponseTree n Bool, t.depth ≤ n ∧ ∀ x, t.eval x = f x := by
  classical
  let l := (Finset.univ : Finset (Fin n)).toList
  let a := fun _ : Fin n => false
  refine ⟨readCoordinates f l a, ?_, ?_⟩
  · simpa [l] using read_coordinates_depth f l a
  · intro x
    apply read_coordinates_eval
    simp [l]

/-- Weighted squared error is a polynomial statistic for the transfer of an actual decision
tree from the Bernoulli law to its matched uniform slice. -/
theorem tree_mean_square_product_slice (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {d : ℕ} (f : (Fin n → Bool) → ℝ) (hd : CubeDegreeLE d f)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (t : ResponseTree n Bool)
    (ht : ∀ x, t.eval x ∈ Set.Icc 0 1) :
    let err := fun x => (t.eval x-f x)^2
    |cubeExpect n (muWeight p n) err - cubeExpect n (nuWeight p n) err| ≤
      8*((2 * max t.depth d : ℕ) : ℝ)^2 / Real.sqrt n := by
  let m := max t.depth d
  have hdiff := cube_degree_sub (enlarge_degree (response_tree_degree t) (le_max_left t.depth d))
    (enlarge_degree hd (le_max_right t.depth d))
  have hs : CubeDegreeLE (2*m) (fun x => (t.eval x-f x)^2) := by
    simpa only [two_mul, pow_two] using cube_degree_mul hdiff hdiff
  have hb (x) : (t.eval x-f x)^2 ∈ Set.Icc (0:ℝ) 1 := by
    have hx := ht x
    have hy := hf x
    exact ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).2
      (abs_le.mpr ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩)⟩
  exact cube_product_slice_expectation_error hp0 hp1 hb hs

/-- A bounded product-law predictor transfers to the matched slice at mean absolute error
at most ε. A large cube reuses the given predictor; a cube below the displayed polynomial
size threshold is read in full. -/
theorem exists_slice_tree_of_product_square_estimator (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {d : ℕ} (f : (Fin n → Bool) → ℝ) (hd : CubeDegreeLE d f)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (t : ResponseTree n Bool)
    (ht : ∀ x, t.eval x ∈ Set.Icc 0 1) (ε : ℝ) (hε : 0 < ε)
    (herr : cubeExpect n (muWeight p n) (fun x => (t.eval x-f x)^2) ≤ ε^2/2) :
    ∃ u : ResponseTree n Bool, (∀ x, u.eval x ∈ Set.Icc 0 1) ∧
      (u.depth:ℝ) ≤ max (t.depth:ℝ) ((16*((2*max t.depth d : ℕ):ℝ)^2/ε^2)^2) ∧
      cubeExpect n (nuWeight p n) (fun x => |u.eval x - f x|) ≤ ε := by
  classical
  let L : ℝ := 16*((2*max t.depth d : ℕ):ℝ)^2/ε^2
  by_cases small : (n:ℝ) ≤ L^2
  · obtain ⟨u,hu,he⟩ := exists_exact_response_tree f
    refine ⟨u, fun x => by rw [he]; exact hf x,
      (show (u.depth:ℝ) ≤ n by exact_mod_cast hu).trans (small.trans (le_max_right _ _)), ?_⟩
    simpa [he,cubeExpect] using hε.le
  · have hn : 0 < (n:ℝ) := lt_of_le_of_lt (sq_nonneg _) (lt_of_not_ge small)
    have hL0 : 0 ≤ L := by dsimp [L]; positivity
    have hL : L ≤ Real.sqrt n := (sq_le_sq₀ hL0 (Real.sqrt_nonneg _)).mp (by
      rw [Real.sq_sqrt hn.le]
      exact le_of_lt (lt_of_not_ge small))
    have hscaled := (div_le_iff₀ (sq_pos_of_pos hε)).mp hL
    have hcoef :
        8*((2*max t.depth d : ℕ):ℝ)^2 / Real.sqrt n ≤ ε^2/2 := by
      apply (div_le_iff₀ (Real.sqrt_pos.2 hn)).2
      linarith only [hscaled]
    have bounds := tree_mean_square_product_slice p hp0 hp1 f hd hf t ht
    have hdist := (abs_le.mp bounds).1
    let e := fun x => |t.eval x-f x|
    have he2 : (fun x => e x ^ 2) = fun x => (t.eval x - f x)^2 := by
      funext x; simp [e]
    have hw := nuWeight_cubeWeight hp0 hp1 n
    have hvar := cubeVar_nonneg n hw e
    rw [cube_var_eq_second_moment_sub_sq n hw e, he2] at hvar
    refine ⟨t, ht, le_max_left _ _, ?_⟩
    change cubeExpect n (nuWeight p n) e ≤ ε
    have ep : 0 ≤ cubeExpect n (nuWeight p n) e :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hw.1 x) (abs_nonneg _)
    apply (sq_le_sq₀ ep hε.le).mp
    linarith only [hvar,herr,hdist,hcoef]
end Qatlib.Papers.Influence26.DistributionSimulation
