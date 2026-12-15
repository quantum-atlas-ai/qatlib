/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module
public import Qatlib.Papers.Influence26.Sharpness.BooleanRows
public import Qatlib.Papers.Influence26.CubeAveraging
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.ClassicalQuery
import Mathlib.Tactic
/-! # The revealment inequality for a deterministic Boolean decision tree

For a read-once exact tree, four times Boolean variance is bounded by the sum of the
coordinate flip influences weighted by the probabilities of querying the coordinates.
The proof recursively compares disagreement on the same input to disagreement on
independent inputs. Resampling a queried bit costs half its flip probability.
-/
@[expose] public section
namespace Qatlib.Papers.Influence26.Sharpness.Revealment
open Qatlib.Papers.Influence26 (Cube card_cube flip_involutive mean_flip uniformMean)
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open scoped BigOperators
noncomputable section
variable {n : ℕ}
private abbrev Tree (n : ℕ) := BoolQueryTree (Fin n) Bool

/-- Every address occurring anywhere in a finite query tree. -/
def labels : BoolQueryTree (Fin n) Bool → Finset (Fin n)
  | .halt _ => ∅
  | .ask i a b => insert i (labels a ∪ labels b)

/-- Along every path a coordinate is queried at most once. -/
def ReadOnce : BoolQueryTree (Fin n) Bool → Prop
  | .halt _ => True
  | .ask i a b => i ∉ labels a ∧ i ∉ labels b ∧ ReadOnce a ∧ ReadOnce b

/-- The set of addresses actually revealed on an input. -/
def path (x : Cube n) : BoolQueryTree (Fin n) Bool → Finset (Fin n)
  | .halt _ => ∅
  | .ask i a b => insert i (if x i then path x b else path x a)

/-- The probability of querying a fixed address under the uniform input law. -/
def probability (t : BoolQueryTree (Fin n) Bool) (j : Fin n) : ℝ :=
  uniformMean (fun x => if j ∈ path x t then 1 else 0)

private def out (t : Tree n) (x : Cube n) : Bool := (BoolQueryTree.Run x t).1
private def dist (a b : Bool) : ℝ := if a=b then 0 else 1
private def same (f g : Cube n → Bool) := uniformMean (fun x => dist (f x) (g x))
private def apart (f g : Cube n → Bool) :=
  uniformMean (fun y => uniformMean (fun x => dist (f y) (g x)))
private def weight (g : Cube n → Bool) (j : Fin n) :=
  uniformMean (fun x => dist (g x) (g (Qatlib.Papers.Influence26.flip j x)))
private def paid (t : Tree n) (g : Cube n → Bool) :=
  uniformMean (fun x => ∑ j ∈ path x t, weight g j)

private theorem add_mean (f g : Cube n → ℝ) :
    uniformMean (fun x => f x + g x) = uniformMean f + uniformMean g := by
  simp [uniformMean,Finset.sum_add_distrib,add_div]
private theorem scale_mean (c : ℝ) (f : Cube n → ℝ) :
    uniformMean (fun x => c*f x) = c*uniformMean f := by
  simp only [uniformMean, ← Finset.mul_sum]; ring
private theorem const_mean (c : ℝ) : uniformMean (fun _ : Cube n => c)=c := by
  simp [uniformMean]
private theorem le_mean (f g : Cube n → ℝ) (h : ∀ x, f x ≤ g x) : uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)
private theorem pair_le (i : Fin n) (f g : Cube n → ℝ)
    (h : ∀ x, f x + f (Qatlib.Papers.Influence26.flip i x) ≤ g x + g (Qatlib.Papers.Influence26.flip i x)) : uniformMean f ≤ uniformMean g := by
  have hh := le_mean (fun x => f x+f (Qatlib.Papers.Influence26.flip i x)) (fun x => g x+g (Qatlib.Papers.Influence26.flip i x)) h
  rw [add_mean,add_mean,mean_flip,mean_flip] at hh
  linarith
private theorem branch_mean (i : Fin n) (f a b : Cube n → ℝ)
    (hb : ∀ x, f x = if x i then b x else a x)
    (ha0 : ∀ x, a (Qatlib.Papers.Influence26.flip i x) = a x) (hb0 : ∀ x, b (Qatlib.Papers.Influence26.flip i x)=b x) :
    2*uniformMean f = uniformMean a + uniformMean b := by
  have hx (x) : f x + f (Qatlib.Papers.Influence26.flip i x) = a x + b x := by
    rw [hb x,hb (Qatlib.Papers.Influence26.flip i x),ha0,hb0]
    have he : Qatlib.Papers.Influence26.flip i x i = !(x i) := by simp [Qatlib.Papers.Influence26.flip]
    cases e : x i <;> simp [he,e,add_comm]
  have hh := congrArg uniformMean (funext hx)
  change uniformMean (fun x => f x+f (Qatlib.Papers.Influence26.flip i x))=uniformMean (fun x => a x+b x) at hh
  rw [add_mean,add_mean,mean_flip] at hh
  linarith

private theorem sublabels (x : Cube n) (t : Tree n) : path x t ⊆ labels t := by
  induction t with
  | halt b => simp [path,labels]
  | ask j a b ha hb =>
    cases e : x j <;> simp only [path,labels,e,Bool.false_eq_true,↓reduceIte]
    · exact Finset.insert_subset_insert j (ha.trans Finset.subset_union_left)
    · exact Finset.insert_subset_insert j (hb.trans Finset.subset_union_right)

private theorem unchanged (t : Tree n) (i : Fin n) (free : i ∉ labels t) (x : Cube n) :
    out t (Qatlib.Papers.Influence26.flip i x) = out t x ∧ path (Qatlib.Papers.Influence26.flip i x) t = path x t := by
  induction t with
  | halt b => exact ⟨rfl,rfl⟩
  | ask j a b ha hb =>
    have e : j ≠ i := by intro h; subst j; exact free (by simp [labels])
    have h0 := ha (fun hm => free (by simp [labels,hm]))
    have h1 := hb (fun hm => free (by simp [labels,hm]))
    have bit : Qatlib.Papers.Influence26.flip i x j=x j := by simp [Qatlib.Papers.Influence26.flip,e]
    cases h : x j with
    | false => simpa [out,BoolQueryTree.Run,path,h,bit] using
        And.intro h0.1 (congrArg (insert j) h0.2)
    | true => simpa [out,BoolQueryTree.Run,path,h,bit] using
        And.intro h1.1 (congrArg (insert j) h1.2)

private theorem path_weight (t : Tree n) (g : Cube n → Bool) :
    paid t g = ∑ j, probability t j * weight g j := by
  classical
  unfold paid probability uniformMean
  simp_rw [div_mul_eq_mul_div,Finset.sum_mul]
  rw [← Finset.sum_div,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter]
  congr 1
  ext j; simp

private theorem weight_eq (g : Cube n → Bool) (j : Fin n) :
    weight g j = InfluenceBound.infl g j := by
  classical
  have hf (x : Cube n) : Qatlib.Papers.Influence26.flip j x = InfluenceBound.flipSet x {j} := by
    funext k; simp [Qatlib.Papers.Influence26.flip, InfluenceBound.flipSet]
  have h (x : Cube n) : dist (g x) (g (Qatlib.Papers.Influence26.flip j x)) =
      (if g (InfluenceBound.flipSet x {j}) ≠ g x then (1:ℝ) else 0) := by
    rw [hf]
    by_cases e : g (InfluenceBound.flipSet x {j}) = g x
    · simp [dist,e]
    · simp [dist,e,Ne.symm e]
  simp only [weight,uniformMean,h,Finset.sum_boole,card_cube,InfluenceBound.infl,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat]

private theorem recursive_coupling (g : Cube n → Bool) (t : Tree n) (good : ReadOnce t) :
    apart (out t) g ≤ same (out t) g + paid t g / 2 := by
  classical
  induction t with
  | halt c =>
    unfold apart same paid
    change uniformMean (fun _ : Cube n => uniformMean (fun x => dist c (g x))) ≤
      uniformMean (fun x => dist c (g x)) + uniformMean (fun x : Cube n => ∑ j ∈ path x (.halt c), weight g j)/2
    simp [path,const_mean]
  | ask i a b ia ib =>
    obtain ⟨fa,fb,ga,gb⟩ := good
    have sa (x) := unchanged a i fa x
    have sb (x) := unchanged b i fb x
    have qout (x : Cube n) :
        out (.ask i a b) x = if x i then out b x else out a x := by
      cases hx : x i <;> simp [out,BoolQueryTree.Run,hx]
    let d := fun v => uniformMean (fun x => dist v (g x))
    have eqA : 2*apart (out (.ask i a b)) g = apart (out a) g + apart (out b) g := by
      apply branch_mean i (fun x => d (out (.ask i a b) x)) (fun x => d (out a x)) (fun x => d (out b x))
      · intro x; rw [qout]; cases hx : x i <;> simp
      · exact fun x => congrArg d (sa x).1
      · exact fun x => congrArg d (sb x).1
    let cost := fun (t : Tree n) (x : Cube n) => ∑ j ∈ path x t, weight g j
    have ec (x : Cube n) : cost (.ask i a b) x =
        weight g i + (if x i then cost b x else cost a x) := by
      have na : i ∉ path x a := fun h => fa (sublabels x a h)
      have nb : i ∉ path x b := fun h => fb (sublabels x b h)
      cases e : x i <;> simp [cost,path,e,na,nb]
    have rc := branch_mean i (fun x => if x i then cost b x else cost a x)
      (cost a) (cost b) (fun _ => rfl)
      (fun x => by dsimp [cost]; rw [(sa x).2]) (fun x => by dsimp [cost]; rw [(sb x).2])
    have eqC : 2*paid (.ask i a b) g = 2*weight g i + paid a g + paid b g := by
      change 2 * uniformMean (cost (.ask i a b)) = 2 * weight g i + uniformMean (cost a)+uniformMean (cost b)
      rw [funext ec,add_mean,const_mean]
      linarith
    have localStep := pair_le i
      (fun x => dist (out a x) (g x)+dist (out b x) (g x))
      (fun x => 2*dist (out (.ask i a b) x) (g x) + dist (g x) (g (Qatlib.Papers.Influence26.flip i x)))
      (by
        intro x
        simp only [qout,(sa x).1,(sb x).1,flip_involutive i x]
        have bit : Qatlib.Papers.Influence26.flip i x i = !(x i) := by simp [Qatlib.Papers.Influence26.flip]
        rw [bit]
        cases x i <;> cases out a x <;> cases out b x <;>
          cases g x <;> cases g (Qatlib.Papers.Influence26.flip i x) <;> norm_num [dist])
    rw [add_mean,add_mean,scale_mean] at localStep
    change same (out a) g + same (out b) g ≤ 2*same (out (.ask i a b)) g + weight g i at localStep
    linarith only [eqA,eqC,localStep,ia ga,ib gb]

private theorem independent_self (g : Cube n → Bool) :
    apart g g = 2*outputMass g true * outputMass g false := by
  classical
  have mass (b : Bool) :
      uniformMean (fun x => if g x = b then (1:ℝ) else 0) = outputMass g b := by
    simp [uniformMean,outputMass,InfluenceBound.mean]
  have d (b : Bool) : uniformMean (fun x => dist b (g x)) = outputMass g (!b) := by
    rw [← mass]
    apply congrArg uniformMean; funext x; cases b <;> cases g x <;> norm_num [dist]
  have decom (y : Cube n) : outputMass g (!(g y)) =
      outputMass g false*(if g y = true then 1 else 0) +
      outputMass g true*(if g y = false then 1 else 0) := by
    cases e : g y <;> simp
  unfold apart
  simp_rw [d,decom]
  rw [add_mean,scale_mean,scale_mean,mass,mass]
  ring

/-- For any deterministic read-once tree computing g exactly, four times the uniform
indicator variance is bounded by the sum of actual query probabilities times flip influences. -/
theorem decision_tree_influence_inequality (t : BoolQueryTree (Fin n) Bool) (g : Cube n → Bool)
    (read_once : ReadOnce t) (correct : ∀ x, (BoolQueryTree.Run x t).1 = g x) :
    4 * outputMass g true * outputMass g false ≤
      ∑ i, probability t i * InfluenceBound.infl g i := by
  have eqg : out t = g := funext correct
  have hs : same g g = 0 := by simp [same,dist,const_mean]
  have hh := recursive_coupling g t read_once
  rw [eqg,independent_self,hs,zero_add,path_weight] at hh
  simp_rw [weight_eq] at hh
  linarith
end
end Qatlib.Papers.Influence26.Sharpness.Revealment
