/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Papers.Influence26.CubeAveraging
public import Qatlib.Papers.AADistrib26.MainResults.DecisionTreeDerandomization
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.CubeQueryInterfaces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bounded-depth real-output decision tree on the uniform Boolean cube

The induction amortizes squared flip influences across the two actual restrictions.
The analytic input is a coordinate-influence lower bound on bounded, low-degree
polynomials of high variance. The output is a deterministic adaptive tree.
-/
@[expose] public section
namespace Qatlib.Papers.Influence26.UniformSimulation
open Qatlib.Papers.Influence26 (Cube mean_flip uniformMean variance zeroOneInfluence)
open Qatlib.Papers.Influence26
open Qatlib.Papers.AADistrib26
open Qatlib.Concepts.ProbabilityCore.DistributionAA
open scoped BigOperators
noncomputable section
variable {n : ℕ}


/-- Fix a coordinate while retaining the original ambient cube. -/
def pin (i : Fin n) (b : Bool) (x : Cube n) : Cube n :=
  fun j => if j = i then b else x j

/-- A function that ignores one specified coordinate. -/
def Ignores (g : Cube n → ℝ) (i : Fin n) : Prop := ∀ x, g (Qatlib.Papers.Influence26.flip i x) = g x

/-- The sum of the raw squared coordinate flip differences on the uniform cube. -/
def energy (g : Cube n → ℝ) : ℝ := ∑ j, zeroOneInfluence g j

/-- Pinning a bit to its current value preserves the point. -/
private theorem pin_self (x : Cube n) (i : Fin n) : pin i (x i) x = x := by
  funext j
  by_cases e : j = i <;> simp [pin, e]

/-- Pinning a bit to its opposite flips exactly that coordinate. -/
private theorem pin_opposite (x : Cube n) (i : Fin n) : pin i (!x i) x = Qatlib.Papers.Influence26.flip i x := by
  funext j
  by_cases e : j = i <;> simp [pin, Qatlib.Papers.Influence26.flip, e]

/-- Pinning erases a flip of the same coordinate. -/
private theorem pin_flip_same (x : Cube n) (i : Fin n) (b : Bool) :
    pin i b (Qatlib.Papers.Influence26.flip i x) = pin i b x := by
  funext j
  by_cases e : j = i <;> simp [pin, Qatlib.Papers.Influence26.flip, e]

/-- Pinning and flipping distinct coordinates commute. -/
private theorem pin_flip_other (x : Cube n) (i j : Fin n) (b : Bool) (h : j ≠ i) :
    pin i b (Qatlib.Papers.Influence26.flip j x) = Qatlib.Papers.Influence26.flip j (pin i b x) := by
  funext k
  by_cases e : k = i
  · subst k; simp [pin, Qatlib.Papers.Influence26.flip, Ne.symm h]
  · by_cases q : k = j <;> simp [pin, Qatlib.Papers.Influence26.flip, e, q, h]

/-- Uniform averaging preserves addition. -/
private theorem avg_add (f g : Cube n → ℝ) :
    uniformMean (fun x => f x + g x) = uniformMean f + uniformMean g := by
  simp only [uniformMean, Finset.sum_add_distrib]; ring

/-- Uniform averaging commutes with scalar multiplication. -/
private theorem avg_scale (c : ℝ) (f : Cube n → ℝ) :
    uniformMean (fun x => c * f x) = c * uniformMean f := by
  simp only [uniformMean, ← Finset.mul_sum]; ring

/-- The mean of a constant equals its value. -/
theorem avg_const (c : ℝ) : uniformMean (fun _ : Cube n => c) = c := by
  simp [uniformMean]

/-- A pointwise upper bound also holds after uniform averaging. -/
theorem avg_mono {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) :
    uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

/-- Pointwise equal functions have the same mean. -/
private theorem avg_congr {f g : Cube n → ℝ} (h : ∀ x, f x = g x) :
    uniformMean f = uniformMean g := congrArg uniformMean (funext h)

/-- Averaging over pairs related by a bit flip gives the stated identity of means. -/
private theorem pair_rule (i : Fin n) (f u v : Cube n → ℝ)
    (h : ∀ x, f x + f (Qatlib.Papers.Influence26.flip i x) = u x + v x) :
    2 * uniformMean f = uniformMean u + uniformMean v := by
  have e := avg_congr h
  rw [avg_add, avg_add, mean_flip] at e
  linarith

/-- The cube mean splits equally between the two possible values of a coordinate. -/
private theorem split_mean (i : Fin n) (f : Cube n → ℝ) :
    2 * uniformMean f = uniformMean (fun x => f (pin i false x)) +
      uniformMean (fun x => f (pin i true x)) := by
  apply pair_rule i
  intro x
  have h := pin_self x i
  have h' := pin_opposite x i
  cases e : x i <;> simp [e] at h h' <;> simp [h, h', add_comm]

/-- For functions ignoring the branching coordinate, selecting a branch averages the two means. -/
private theorem split_choice (i : Fin n) (u v : Cube n → ℝ) (hu : Ignores u i)
    (hv : Ignores v i) :
    2 * uniformMean (fun x => if x i then v x else u x) = uniformMean u + uniformMean v := by
  apply pair_rule i
  intro x
  have hf : Qatlib.Papers.Influence26.flip i x i = !x i := by simp [Qatlib.Papers.Influence26.flip]
  cases e : x i <;> simp [e, hf, hu x, hv x, add_comm]

/-- The raw squared-flip influence is nonnegative. -/
private theorem infl_nonneg (f : Cube n → ℝ) (i : Fin n) : 0 ≤ zeroOneInfluence f i := by
  unfold zeroOneInfluence uniformMean
  positivity

/-- The sum of the squared-flip influences is nonnegative. -/
private theorem cost_nonneg (f : Cube n → ℝ) : 0 ≤ energy f :=
  Finset.sum_nonneg fun j _ => infl_nonneg f j

/-- A single coordinate contributes at most the total influence. -/
private theorem probe_le_cost (f : Cube n → ℝ) (i : Fin n) :
    zeroOneInfluence f i ≤ energy f :=
  Finset.single_le_sum (fun j _ => infl_nonneg f j) (Finset.mem_univ i)

/-- A bit ignored by the function has zero influence. -/
private theorem infl_zero {f : Cube n → ℝ} {i : Fin n} (h : Ignores f i) :
    zeroOneInfluence f i = 0 := by
  have hi : ∀ x, f (Qatlib.Papers.Influence26.flip i x) = f x := h
  simp [zeroOneInfluence, hi, uniformMean]

/-- The restricted function ignores its pinned bit. -/
private theorem pin_zero (f : Cube n → ℝ) (i : Fin n) (b : Bool) :
    zeroOneInfluence (fun x => f (pin i b x)) i = 0 :=
  infl_zero (fun x => congrArg f (pin_flip_same x i b))

/-- A uniform random answer decreases the sum of all influences by exactly the selected influence. -/
theorem energy_pin (f : Cube n → ℝ) (i : Fin n) :
    energy (fun x => f (pin i false x)) + energy (fun x => f (pin i true x)) =
      2 * (energy f - zeroOneInfluence f i) := by
  let s := Finset.univ.erase i
  have cut (g : Cube n → ℝ) :
      (∑ j ∈ s, zeroOneInfluence g j) + zeroOneInfluence g i = energy g :=
    Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have rest :
      (∑ j ∈ s, zeroOneInfluence (fun x => f (pin i false x)) j) +
      (∑ j ∈ s, zeroOneInfluence (fun x => f (pin i true x)) j) =
      2 * (∑ j ∈ s, zeroOneInfluence f j) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have eqn := split_mean i (fun x => (f x - f (Qatlib.Papers.Influence26.flip j x)) ^ 2)
    simpa only [zeroOneInfluence, pin_flip_other _ i j _ hji] using eqn.symm
  have e0 := cut (fun x => f (pin i false x))
  have e1 := cut (fun x => f (pin i true x))
  rw [pin_zero, add_zero] at e0 e1
  linarith [cut f]

/-- Fixing a bit leaves the polynomial degree upper bound valid on the original cube. -/
theorem degree_pin {f : Cube n → ℝ} {d : ℕ} (hd : CubeDegreeLE d f) (i : Fin n) (b : Bool) :
    CubeDegreeLE d (fun x => f (pin i b x)) := by
  obtain ⟨P,hP,evalP⟩ := cube_degree_to_mv_polynomial hd
  let Q : Fin n → MvPolynomial (Fin n) ℝ :=
    fun j => if j = i then MvPolynomial.C (if b then 1 else 0) else MvPolynomial.X j
  have hQ (j : Fin n) : (Q j).totalDegree ≤ 1 := by
    dsimp [Q]; split_ifs <;> simp
  have hdeg : (P.eval₂ MvPolynomial.C Q).totalDegree ≤ d :=
    (cube_mv_substitution_degree P Q hQ).trans (by simpa using hP)
  have hfun : (fun x : Cube n => MvPolynomial.eval (fun j => if x j then (1:ℝ) else 0)
             (P.eval₂ MvPolynomial.C Q)) = (fun x => f (pin i b x)) := by
    funext x
    rw [← MvPolynomial.eval_assoc]
    have vars : (fun j => MvPolynomial.eval (fun k => if x k then (1:ℝ) else 0) (Q j)) =
        (fun j => if pin i b x j then (1:ℝ) else 0) := by
      funext j
      by_cases hj : j = i <;> simp [Q, pin, hj]
    change MvPolynomial.eval
        (fun j => MvPolynomial.eval (fun k => if x k then (1:ℝ) else 0) (Q j)) P = _
    rw [vars, evalP]
  rw [← hfun]
  exact cube_degree_of_mv_polynomial (P.eval₂ MvPolynomial.C Q) hdeg

/-- A single-input failure indicator for a tree implementing the acceptance estimate. -/
def loss (eps : ℝ) (f : Cube n → ℝ) (t : ResponseTree n Bool) (x : Cube n) : ℝ :=
  if eps < |t.eval x - f x| then 1 else 0

/-- Uniform probability of a prediction error larger than the prescribed tolerance. -/
def risk (eps : ℝ) (f : Cube n → ℝ) (t : ResponseTree n Bool) : ℝ := uniformMean (loss eps f t)

/-- The mass of inputs on which the estimate fails is at most one. -/
theorem risk_le_one (eps : ℝ) (f : Cube n → ℝ) (t : ResponseTree n Bool) : risk eps f t ≤ 1 := by
  rw [risk, ← avg_const (n := n) 1]
  apply avg_mono
  intro x; unfold loss; split <;> norm_num

/-- Predicting the mean bounds the error-event mass by variance divided by squared tolerance. -/
private theorem cheb_leaf {eps : ℝ} (heps : 0 < eps) (f : Cube n → ℝ) :
    risk eps f (.leaf (uniformMean f)) ≤ variance f / eps^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos heps)).2
  have h (x : Cube n) :
      eps^2 * loss eps f (.leaf (uniformMean f)) x ≤ (f x - uniformMean f)^2 := by
    unfold loss
    change (eps^2 * (if eps < |uniformMean f - f x| then (1:ℝ) else 0)) ≤ _
    split_ifs with h
    · have hs := pow_le_pow_left₀ heps.le h.le 2
      rw [sq_abs] at hs
      nlinarith only [hs]
    · simp [sq_nonneg]
  have h' := avg_mono h
  rw [avg_scale] at h'
  simpa only [risk, variance, mul_comm] using h'

private def fork (j : Fin n) (t₀ t₁ : ResponseTree n Bool) : ResponseTree n Bool :=
  .query j (fun b => if b then t₁ else t₀)

/-- A binary query adds at most one to a common depth bound for its children. -/
private theorem fork_depth {j : Fin n} {k : ℕ} {t₀ t₁ : ResponseTree n Bool}
    (h₀ : t₀.depth ≤ k) (h₁ : t₁.depth ≤ k) : (fork j t₀ t₁).depth ≤ k+1 := by
  change 1 + Finset.univ.sup (fun b : Bool => (if b then t₁ else t₀).depth) ≤ k+1
  have hs : Finset.univ.sup (fun b : Bool => (if b then t₁ else t₀).depth) ≤ k := by
    apply Finset.sup_le
    intro b _
    cases b <;> simp [h₀,h₁]
  omega

/-- The uniform error mass of a query is the mean of the conditional child errors. -/
private theorem fork_risk (eps : ℝ) (f : Cube n → ℝ) (i : Fin n) (t₀ t₁ : ResponseTree n Bool)
    (hi₀ : Ignores (fun x => t₀.eval x) i) (hi₁ : Ignores (fun x => t₁.eval x) i) :
    2 * risk eps f (fork i t₀ t₁) =
      risk eps (fun x => f (pin i false x)) t₀ + risk eps (fun x => f (pin i true x)) t₁ := by
  let l := fun b : Bool => loss eps (fun x => f (pin i b x)) (if b then t₁ else t₀)
  have hi (b : Bool) : Ignores (l b) i := by
    intro x
    cases b <;> simp [l, loss, pin_flip_same, hi₀ x, hi₁ x]
  have he := split_choice i (l false) (l true) (hi false) (hi true)
  have point (x : Cube n) :
      loss eps f (fork i t₀ t₁) x = (if x i then l true x else l false x) := by
    have hpin := pin_self x i
    cases h : x i <;> simp [h] at hpin <;> simp [h, fork, ResponseTree.eval, l, loss, hpin]
  rw [risk, avg_congr point]
  simpa only [l, Bool.false_eq_true, ↓reduceIte, risk] using he

/-- Bounded-depth simulation with explicit energy amortization. The analytic hypothesis is a
coordinate gain for high-variance bounded cube polynomials; the tree and its guarantee are
constructed by induction. No pre-existing simulator or decision-tree stopping rule is assumed. -/
theorem exists_tree_of_coordinate_gain (d : ℕ) (eps v a : ℝ) (heps : 0 < eps)
    (hv : 0 ≤ v) (ha : 0 < a)
    (gain : ∀ g : Cube n → ℝ, CubeDegreeLE d g → (∀ x, g x ∈ Set.Icc 0 1) →
      v < variance g → ∃ j, a ≤ zeroOneInfluence g j)
    (k : ℕ) (f : Cube n → ℝ) (hd : CubeDegreeLE d f) (hb : ∀ x, f x ∈ Set.Icc 0 1) :
    ∃ tree : ResponseTree n Bool, tree.depth ≤ k ∧
      (∀ i, Ignores f i → Ignores (fun x => tree.eval x) i) ∧
      a * ((k:ℝ)+1) * (risk eps f tree - v/eps^2) ≤ energy f := by
  let η := v/eps^2
  have hη : 0 ≤ η := div_nonneg hv (sq_nonneg _)
  induction k generalizing f with
  | zero =>
    refine ⟨.leaf (uniformMean f), le_rfl, fun _ _ _ => rfl, ?_⟩
    by_cases low : variance f ≤ v
    · have hr := (cheb_leaf heps f).trans (div_le_div_of_nonneg_right low (sq_nonneg eps))
      have hnon := mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hr)
      simpa using hnon.trans (cost_nonneg f)
    · obtain ⟨j, hj⟩ := gain f hd hb (lt_of_not_ge low)
      have he := hj.trans (probe_le_cost f j)
      have hunit : risk eps f (.leaf (uniformMean f)) - η ≤ 1 := by
        linarith [risk_le_one eps f (.leaf (uniformMean f))]
      have hmul := mul_le_mul_of_nonneg_left hunit ha.le
      simpa [η] using (show a*(risk eps f (.leaf (uniformMean f)) - η) ≤ energy f by
        linarith only [he, hmul])
  | succ k ih =>
    by_cases low : variance f ≤ v
    · refine ⟨.leaf (uniformMean f), Nat.zero_le _, fun _ _ _ => rfl, ?_⟩
      have hr := (cheb_leaf heps f).trans (div_le_div_of_nonneg_right low (sq_nonneg eps))
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hr)).trans
        (cost_nonneg f)
    · obtain ⟨j,hj⟩ := gain f hd hb (lt_of_not_ge low)
      let g := fun (b : Bool) (x : Cube n) => f (pin j b x)
      obtain ⟨t₀,h₀,ind₀,pay₀⟩ := ih (g false) (degree_pin hd j false) (fun x => hb _)
      obtain ⟨t₁,h₁,ind₁,pay₁⟩ := ih (g true) (degree_pin hd j true) (fun x => hb _)
      have hide (b : Bool) : Ignores (g b) j := fun x => congrArg f (pin_flip_same x j b)
      have inherit {i : Fin n} (hij : i ≠ j) (hidef : Ignores f i) (b : Bool) :
          Ignores (g b) i := by
        intro x
        change f (pin j b (Qatlib.Papers.Influence26.flip i x)) = f (pin j b x)
        rw [pin_flip_other x j i b hij, hidef (pin j b x)]
      refine ⟨fork j t₀ t₁, fork_depth h₀ h₁, ?_, ?_⟩
      · intro i hidef
        have hij : i ≠ j := by
          intro eq; subst i
          rw [infl_zero hidef] at hj
          exact (not_lt_of_ge hj) ha
        intro x
        have hf : Qatlib.Papers.Influence26.flip i x j = x j := by simp [Qatlib.Papers.Influence26.flip, Ne.symm hij]
        have z := ind₀ i (inherit hij hidef false) x
        have o := ind₁ i (inherit hij hidef true) x
        cases h : x j
        · simpa only [fork, ResponseTree.eval, hf, h, Bool.false_eq_true, ↓reduceIte] using z
        · simpa only [fork, ResponseTree.eval, hf, h, ↓reduceIte] using o
      · have split := fork_risk eps f j t₀ t₁ (ind₀ j (hide false)) (ind₁ j (hide true))
        have pay := energy_pin f j
        change 2*risk eps f (fork j t₀ t₁) = risk eps (g false) t₀ + risk eps (g true) t₁ at split
        change energy (g false) + energy (g true) = 2*(energy f - zeroOneInfluence f j) at pay
        let r := risk eps f (fork j t₀ t₁)
        have avg :
            2*(a*((k:ℝ)+1)*(r-η)) =
            a*((k:ℝ)+1)*(risk eps (g false) t₀-η) + a*((k:ℝ)+1)*(risk eps (g true) t₁-η) := by
          calc
            _ = a*((k:ℝ)+1)*(2*r-2*η) := by ring
            _ = _ := by rw [show 2*r = _ from split]; ring
        have one : r - η ≤ 1 := by dsimp [r]; linarith [risk_le_one eps f (fork j t₀ t₁)]
        change a*((k:ℝ)+1)*(risk eps (g false) t₀-η) ≤ energy (g false) at pay₀
        change a*((k:ℝ)+1)*(risk eps (g true) t₁-η) ≤ energy (g true) at pay₁
        simp only [Nat.cast_succ]
        change a*((k:ℝ)+1+1)*(r-η) ≤ energy f
        have hfinal := mul_le_mul_of_nonneg_left one ha.le
        nlinarith only [avg,pay₀,pay₁,pay,hj,hfinal]

end
end Qatlib.Papers.Influence26.UniformSimulation
