/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Papers.Influence26.QuerySimulation.ProductSplit
public import Qatlib.Papers.Influence26.QuerySimulation.DecisionTree
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.DistributionAA.DegreeInfluenceBounds

/-! # Bounded-depth decision-tree estimation under a biased product distribution

On a product input law, the yet-unseen bits retain their common bias. The
expected decrease of the total raw squared influence therefore equals the
influence of the next query. The approximation guarantee is for squared error.
-/
@[expose] public section
namespace Qatlib.Papers.Influence26.BiasedSimulation
open Qatlib.Papers.Influence26 (Cube)
open Qatlib.Papers.Influence26
open Qatlib.Papers.Influence26.UniformSimulation (pin degree_pin)
open Qatlib.Papers.AADistrib26
open Qatlib.Concepts.ProbabilityCore.DistributionAA
open scoped BigOperators
noncomputable section
variable {n : ℕ}

/-- Mean squared prediction error of a classical real-valued tree on Bernoulli product inputs. -/
def productMSE (p : ℝ) (f : Cube n → ℝ) (t : ResponseTree n Bool) : ℝ :=
  cubeExpect n (muWeight p n) (fun x => (t.eval x - f x)^2)

/-- Independence of a coordinate under either possible pinning. -/
def Inert (f : Cube n → ℝ) (j : Fin n) : Prop :=
  ∀ (b : Bool) (x : Cube n), f (pin j b x) = f x

/-- Replacing an already assigned value overrides the earlier assignment. -/
private theorem pin_twice (j : Fin n) (b c : Bool) (x : Cube n) :
    pin j b (pin j c x) = pin j b x := by
  funext i
  by_cases h : i=j <;> simp [pin, h]

/-- Setting distinct bits commutes. -/
private theorem pin_commute (i j : Fin n) (bi bj : Bool) (x : Cube n) (h : i ≠ j) :
    pin i bi (pin j bj x) = pin j bj (pin i bi x) := by
  funext k
  by_cases hi : k=i
  · subst k; simp [pin, h]
  · by_cases hj : k=j <;> simp [pin, hi, hj, Ne.symm h]

/-- Setting one bit commutes with flipping another bit. -/
private theorem pin_flip_commute (i j : Fin n) (b : Bool) (x : Cube n) (h : i ≠ j) :
    pin j b (cubeFlip x i) = cubeFlip (pin j b x) i := by
  funext k
  by_cases hi : k=i
  · subst k; simp [pin, cubeFlip, h]
  · by_cases hj : k=j <;> simp [pin, cubeFlip, hi, hj, Ne.symm h]

/-- A fixed bit ignores its former value. -/
private theorem pin_flip_erase (j : Fin n) (b : Bool) (x : Cube n) :
    pin j b (cubeFlip x j) = pin j b x := by
  funext k
  by_cases h : k=j <;> simp [pin, cubeFlip, h]

/-- Inert coordinates have zero raw influence for every input law. -/
private theorem inert_zero (p : ℝ) {f : Cube n → ℝ} {i : Fin n} (h : Inert f i) :
    cubeInf n (muWeight p n) f i = 0 := by
  have he (x : Cube n) : f (cubeFlip x i) = f x := by
    have hu : cubeFlip x i = pin i (!(x i)) x := by
      funext j; by_cases hj : j=i <;> simp [cubeFlip,pin,hj]
    rw [hu,h]
  simp [cubeInf,cubeExpect,he]

/-- Total raw influence is nonnegative and bounds any one coordinate influence. -/
private theorem energy_dominates {p : ℝ} (hw : CubeWeight n (muWeight p n))
    (f : Cube n → ℝ) (i : Fin n) : cubeInf n (muWeight p n) f i ≤ cubeTotalInf n (muWeight p n) f := by
  have nonneg (j : Fin n) : 0 ≤ cubeInf n (muWeight p n) f j :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hw.1 x) (sq_nonneg _))
  exact Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)

/-- Every query spends exactly its coordinate influence on average over its answer. -/
theorem product_energy_split (p : ℝ) (f : Cube n → ℝ) (i : Fin n) :
    (1-p) * cubeTotalInf n (muWeight p n) (fun x => f (pin i false x)) +
      p * cubeTotalInf n (muWeight p n) (fun x => f (pin i true x)) =
      cubeTotalInf n (muWeight p n) f - cubeInf n (muWeight p n) f i := by
  let w := muWeight p n
  let s := Finset.univ.erase i
  have cut (g : Cube n → ℝ) : (∑ j ∈ s, cubeInf n w g j) + cubeInf n w g i =
      cubeTotalInf n w g := Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have zero (b : Bool) : cubeInf n w (fun x => f (pin i b x)) i = 0 :=
    inert_zero p (fun c x => congrArg f (pin_twice i b c x))
  have rest :
      (1-p)*(∑ j ∈ s, cubeInf n w (fun x => f (pin i false x)) j) +
        p*(∑ j ∈ s, cubeInf n w (fun x => f (pin i true x)) j) =
      ∑ j ∈ s, cubeInf n w f j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have h := (Finset.mem_erase.mp hj).1
    have split := product_expect_pin_split p i (fun x => (f x-f (cubeFlip x j))^2)
    simpa only [cubeInf, w, pin_flip_commute j i _ _ h] using split.symm
  have c₀ := cut (fun x => f (pin i false x))
  have c₁ := cut (fun x => f (pin i true x))
  simp only [zero,add_zero] at c₀ c₁
  change (1-p)*cubeTotalInf n w _ + p*cubeTotalInf n w _ = cubeTotalInf n w f - cubeInf n w f i
  rw [← c₀,← c₁,rest,← cut f]; ring

/-- A bounded estimate and a bounded target give squared loss at most one. -/
private theorem mse_upper {p : ℝ} (hw : CubeWeight n (muWeight p n))
    {f : Cube n → ℝ} {t : ResponseTree n Bool} (hf : ∀ x, f x ∈ Set.Icc 0 1)
    (ht : ∀ x, t.eval x ∈ Set.Icc 0 1) : productMSE p f t ≤ 1 := by
  apply (cube_expect_range hw ?_).2
  intro x
  refine ⟨sq_nonneg _, ?_⟩
  have b : |t.eval x - f x| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(ht x).1,(hf x).2],by linarith [(ht x).2,(hf x).1]⟩
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) b 2

/-- Constant prediction at the product mean has mean squared error exactly the variance. -/
private theorem mse_mean_leaf (p : ℝ) (f : Cube n → ℝ) :
    productMSE p f (.leaf (cubeExpect n (muWeight p n) f)) = cubeVar n (muWeight p n) f := by
  unfold productMSE cubeVar
  congr 1
  funext x
  change (cubeExpect n (muWeight p n) f - f x)^2 = (f x - cubeExpect n (muWeight p n) f)^2
  ring

/-- The square loss of an adaptive query averages the square losses of the two restricted
targets; inertness keeps a child from using the pinned coordinate as an extra random bit. -/
private theorem product_mse_split (p : ℝ) (f : Cube n → ℝ) (i : Fin n) (t : Bool → ResponseTree n Bool)
    (hinert : ∀ b, Inert (fun x => (t b).eval x) i) :
    productMSE p f (.query i t) =
      (1-p)*productMSE p (fun x => f (pin i false x)) (t false) +
       p*productMSE p (fun x => f (pin i true x)) (t true) := by
  have eqn := product_expect_pin_split p i (fun x => ((ResponseTree.query i t).eval x-f x)^2)
  have eqEval (b : Bool) (x : Cube n) : (ResponseTree.query i t).eval (pin i b x) = (t b).eval x := by
    change (t (pin i b x i)).eval (pin i b x) = _
    rw [show pin i b x i = b by simp [pin]]
    exact hinert b b x
  simpa only [productMSE, eqEval] using eqn

/-- Recursive deterministic estimator under a fixed product bias, with the exact influence
payment and an integer worst-depth budget. -/
theorem product_tree_of_gain {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (d : ℕ)
    {v a : ℝ} (hv : 0 ≤ v) (ha : 0 < a)
    (gain : ∀ f : Cube n → ℝ, CubeDegreeLE d f → (∀ x, f x ∈ Set.Icc 0 1) →
      v < cubeVar n (muWeight p n) f → ∃ j, a ≤ cubeInf n (muWeight p n) f j)
    (k : ℕ) (f : Cube n → ℝ) (hd : CubeDegreeLE d f) (hb : ∀ x, f x ∈ Set.Icc 0 1) :
    ∃ t : ResponseTree n Bool, t.depth ≤ k ∧ (∀ x, t.eval x ∈ Set.Icc 0 1) ∧
      (∀ j, Inert f j → Inert (fun x => t.eval x) j) ∧
      a*((k:ℝ)+1)*(productMSE p f t - v) ≤ cubeTotalInf n (muWeight p n) f := by
  let w := muWeight p n
  have hw : CubeWeight n w := muWeight_cubeWeight hp₀ hp₁ n
  have nonneg (g : Cube n → ℝ) : 0 ≤ cubeTotalInf n w g :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun x _ => mul_nonneg (hw.1 x) (sq_nonneg _)))
  induction k generalizing f with
  | zero =>
    let μ := cubeExpect n w f
    refine ⟨.leaf μ, le_rfl, fun _ => cube_expect_range hw hb, fun _ _ _ _ => rfl, ?_⟩
    by_cases low : cubeVar n w f ≤ v
    · have hm : productMSE p f (.leaf μ) = cubeVar n w f := mse_mean_leaf p f
      rw [hm]
      simpa only [Nat.cast_zero,zero_add,mul_one] using
        (show a*(cubeVar n w f-v) ≤ cubeTotalInf n w f from
          (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr low)).trans (nonneg f))
    · obtain ⟨j,hj⟩ := gain f hd hb (lt_of_not_ge low)
      have hI := hj.trans (energy_dominates hw f j)
      have hle : productMSE p f (.leaf μ)-v ≤ 1 := by
        have hh := mse_upper hw hb (t := .leaf μ) (fun _ => cube_expect_range hw hb)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hle ha.le
      simpa using (show a*(productMSE p f (.leaf μ)-v) ≤ cubeTotalInf n w f by
        linarith only [hmul,hI])
  | succ k ih =>
    by_cases low : cubeVar n w f ≤ v
    · refine ⟨.leaf (cubeExpect n w f), Nat.zero_le _, fun _ => cube_expect_range hw hb,
         fun _ _ _ _ => rfl, ?_⟩
      rw [mse_mean_leaf]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr low)).trans (nonneg f)
    · obtain ⟨j,hj⟩ := gain f hd hb (lt_of_not_ge low)
      let g := fun b : Bool => fun x : Cube n => f (pin j b x)
      have kids (b : Bool) := ih (g b) (degree_pin hd j b) (fun x => hb _)
      choose t depth bounded invisible paid using kids
      have inert (b : Bool) : Inert (g b) j := fun c x => congrArg f (pin_twice j b c x)
      refine ⟨.query j t, ?_, ?_, ?_, ?_⟩
      · change 1 + Finset.univ.sup (fun b => (t b).depth) ≤ k+1
        have hh : Finset.univ.sup (fun b => (t b).depth) ≤ k := Finset.sup_le (fun b _ => depth b)
        omega
      · exact fun x => bounded (x j) x
      · intro i hfi b x
        have hij : i ≠ j := by
          intro h; subst i
          rw [inert_zero p hfi] at hj
          exact (not_lt_of_ge hj) ha
        have ff : pin i b x j = x j := by simp [pin,Ne.symm hij]
        have inh : Inert (g (x j)) i := by
          intro c y
          change f (pin j (x j) (pin i c y)) = _
          rw [pin_commute j i (x j) c y (Ne.symm hij)]
          exact hfi c (pin j (x j) y)
        change (t (pin i b x j)).eval (pin i b x) = (t (x j)).eval x
        rw [ff]
        exact invisible (x j) i inh b x
      · let r := productMSE p f (.query j t)
        have split := product_mse_split p f j t (fun b => invisible b j (inert b))
        change r = (1-p)*productMSE p (g false) (t false) + p*productMSE p (g true) (t true) at split
        have pay := product_energy_split p f j
        change (1-p)*cubeTotalInf n w (g false) + p*cubeTotalInf n w (g true) =
          cubeTotalInf n w f - cubeInf n w f j at pay
        have sumPay := add_le_add
          (mul_le_mul_of_nonneg_left (paid false) (sub_nonneg.mpr hp₁))
          (mul_le_mul_of_nonneg_left (paid true) hp₀)
        have avg :
            a*((k:ℝ)+1)*(r-v) =
            (1-p)*(a*((k:ℝ)+1)*(productMSE p (g false) (t false)-v)) +
              p*(a*((k:ℝ)+1)*(productMSE p (g true) (t true)-v)) := by rw [split]; ring
        have hone : r-v ≤ 1 := by
          have hh := mse_upper hw hb (t := .query j t) (fun x => bounded (x j) x)
          change r ≤ 1 at hh
          linarith
        have hlast := mul_le_mul_of_nonneg_left hone ha.le
        change a*((↑(k+1):ℝ)+1)*(r-v) ≤ cubeTotalInf n w f
        push_cast
        nlinarith only [avg,sumPay,pay,hj,hlast]

/-- A product-distribution influence witness yields a dimension-independent polynomial bound
on the worst-case depth to estimate bounded degree-d functions with product mean squared error
at most ε²/2. The estimator remains in the unit interval on every input. -/
theorem product_polynomial_simulation (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1)
    (aa : AAHolds (muFamily p)) :
    ∃ (K : ℝ) (k : ℕ), 0 < K ∧ ∀ (n d : ℕ), 0 < d →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ f : Cube n → ℝ, CubeDegreeLE d f →
      (∀ x, f x ∈ Set.Icc 0 1) → ∃ t : ResponseTree n Bool,
      (t.depth:ℝ) ≤ K*((d:ℝ)/ε)^k ∧ (∀ x, t.eval x ∈ Set.Icc 0 1) ∧ productMSE p f t ≤ ε^2/2 := by
  obtain ⟨c,C,hc,witness⟩ := aa
  let K := 32*(4:ℝ)^C/c
  refine ⟨K, 2+2*C, by dsimp [K]; positivity, ?_⟩
  intro n d hd ε he he1 f hdeg hb
  let v := ε^2/4
  let a := c*(v/(d:ℝ))^C
  have hv : 0 < v := by dsimp [v]; positivity
  have hh : v ≤ 1/4 := by
    have e2 := pow_le_pow_left₀ he.le he1 2
    dsimp [v]
    nlinarith only [e2]
  have ha : 0 < a := by dsimp [a]; positivity
  let B := 32*(d:ℝ)^2/(a*ε^2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have gain (g : Cube n → ℝ) (dg : CubeDegreeLE d g) (bg : ∀ x, g x ∈ Set.Icc 0 1)
      (vg : v < cubeVar n (muWeight p n) g) : ∃ j, a ≤ cubeInf n (muWeight p n) g j :=
    witness n d v hv hh g bg dg vg.le
  obtain ⟨t,ht,hbt,_,hpaid⟩ := product_tree_of_gain hp₀.le hp₁.le d hv.le ha gain (Nat.floor B) f hdeg hb
  refine ⟨t, ?_, hbt, ?_⟩
  · calc
      (t.depth:ℝ) ≤ Nat.floor B := by exact_mod_cast ht
      _ ≤ B := Nat.floor_le hB
      _ = K * (d:ℝ)^(2+C) / ε^(2+2*C) := by
        dsimp [B,a,v,K]
        simp only [div_pow,pow_add,pow_mul]
        field_simp [he.ne', hc.ne', show (d:ℝ) ≠ 0 by positivity]
      _ ≤ K*((d:ℝ)/ε)^(2+2*C) := by
        rw [div_pow, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by dsimp [K]; positivity)
        have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
        exact pow_le_pow_right₀ h1 (by omega)
  · have budget := cube_total_inf_le (muWeight_cubeWeight hp₀.le hp₁.le n) hb hdeg
    have floorGap : B < (Nat.floor B : ℝ)+1 := Nat.lt_floor_add_one B
    have exactB : B*(a*ε^2) = 32*(d:ℝ)^2 := by dsimp [B]; field_simp
    have over := mul_lt_mul_of_pos_right floorGap (mul_pos ha (sq_pos_of_pos he))
    by_contra! bad
    have badScaled := mul_lt_mul_of_pos_left bad
      (show 0 < a*((Nat.floor B:ℝ)+1) by positivity)
    dsimp [v] at hpaid
    nlinarith only [hpaid,budget,over,exactB,badScaled]
end
end Qatlib.Papers.Influence26.BiasedSimulation
