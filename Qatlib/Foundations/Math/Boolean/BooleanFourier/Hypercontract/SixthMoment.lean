/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Math.Boolean.BooleanFourier.CubeExpansion.WalshExpansion
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sixth moments and positive deviations on the Boolean cube

The two-point sixth-moment inequality gives the uniform `L²` to `L⁶` comparison for
real multilinear polynomials. Finite Cauchy–Schwarz then bounds the first absolute
moment and the fraction of assignments above a threshold relative to the mean.
-/

@[expose] public section

namespace Qatlib.Foundations.BooleanFourier.Hypercontract

open CubeExpansion
open scoped BigOperators

/-- Uniform averaging preserves a pointwise comparison. -/
private theorem average_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : uniformMean f ≤ uniformMean g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

/-- The mean square of a product pairing is bounded by the two mean squares. -/
private theorem average_cs {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformMean (fun x => f x * g x) ^ 2 ≤
      uniformMean (fun x => f x ^ 2) * uniformMean (fun x => g x ^ 2) := by
  unfold uniformMean
  rw [div_pow, div_mul_div_comm, ← pow_two]
  exact div_le_div_of_nonneg_right
    (Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) f g) (sq_nonneg _)

/-- A pointwise nonnegative integrand has nonnegative mean. -/
private theorem average_nonneg {α : Type*} [Fintype α] {f : α → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ uniformMean f := by
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

/-- A nonnegative bound on the sixth moments controls the mixed moment. -/
private theorem mixed_sixth {α : Type*} [Fintype α] (f g : α → ℝ) {a b : ℝ}
    (hb : 0 ≤ b) (hf : uniformMean (fun x => f x ^ 6) ≤ a ^ 3)
    (hg : uniformMean (fun x => g x ^ 6) ≤ b ^ 3) :
    uniformMean (fun x => f x ^ 4 * g x ^ 2) ≤ a ^ 2 * b := by
  let u := uniformMean (fun x => f x ^ 4 * g x ^ 2)
  let v := uniformMean (fun x => f x ^ 2 * g x ^ 4)
  have hu : 0 ≤ u := average_nonneg fun _ => by positivity
  have hv : 0 ≤ v := average_nonneg fun _ => by positivity
  have huv : u ^ 2 ≤ a ^ 3 * v := by
    calc
      u ^ 2 ≤ uniformMean (fun x => f x ^ 6) * v := by
        have h := average_cs (fun x => f x ^ 3) (fun x => f x * g x ^ 2)
        simpa only [u, v, mul_pow, ← pow_mul, show (3 : ℕ) * 2 = 6 from rfl,
          show (2 : ℕ) * 2 = 4 from rfl, ← mul_assoc, ← pow_succ] using h
      _ ≤ a ^ 3 * v := mul_le_mul_of_nonneg_right hf hv
  have hvu : v ^ 2 ≤ b ^ 3 * u := by
    calc
      v ^ 2 ≤ uniformMean (fun x => g x ^ 6) * u := by
        have h := average_cs (fun x => g x ^ 3) (fun x => g x * f x ^ 2)
        simpa only [u, v, mul_pow, ← pow_mul, show (3 : ℕ) * 2 = 6 from rfl,
          show (2 : ℕ) * 2 = 4 from rfl, ← mul_assoc, ← pow_succ,
          mul_comm (g _ ^ 4) (f _ ^ 2), mul_comm (g _ ^ 2) (f _ ^ 4)] using h
      _ ≤ b ^ 3 * u := mul_le_mul_of_nonneg_right hg hu
  change u ≤ _
  by_contra! h
  have hp : 0 < u := lt_of_le_of_lt (by positivity) h
  have hh : u ^ 4 ≤ a ^ 6 * b ^ 3 * u := calc
    u ^ 4 = (u ^ 2) ^ 2 := by ring
    _ ≤ (a ^ 3 * v) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) huv _
    _ = a ^ 6 * v ^ 2 := by ring
    _ ≤ a ^ 6 * (b ^ 3 * u) := mul_le_mul_of_nonneg_left hvu (by positivity)
    _ = _ := by ring
  have hcube : u ^ 3 ≤ (a ^ 2 * b) ^ 3 := by
    apply le_of_mul_le_mul_right _ hp
    convert hh using 1 <;> ring
  exact (not_lt_of_ge hcube) (pow_lt_pow_left₀ h (by positivity) (by decide))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluate the terms with supports contained in the selected coordinate set. -/
private noncomputable def restrictPolynomial (s : Finset ι) (a : Finset ι → ℝ)
    (x : SignCube ι) : ℝ := ∑ t ∈ s.powerset, a t * character t x

/-- The weighted squared coefficients for the sixth-moment inequality. -/
private noncomputable def weightedEnergy (s : Finset ι) (a : Finset ι → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, 5 ^ t.card * a t ^ 2

omit [Fintype ι] in
/-- Split the subsets of an enlarged support by membership of its new coordinate. -/
private theorem sum_subsets_insert {i : ι} {s : Finset ι} (hi : i ∉ s)
    (f : Finset ι → ℝ) :
    ∑ t ∈ (insert i s).powerset, f t =
      (∑ t ∈ s.powerset, f t) + ∑ t ∈ s.powerset, f (insert i t) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · congr 1
    refine Finset.sum_image fun t ht u hu h => ?_
    have ht' : i ∉ t := fun hmem => hi (Finset.mem_powerset.mp ht hmem)
    have hu' : i ∉ u := fun hmem => hi (Finset.mem_powerset.mp hu hmem)
    simpa [Finset.erase_insert ht', Finset.erase_insert hu'] using
      congrArg (fun v : Finset ι => v.erase i) h
  · refine Finset.disjoint_left.mpr ?_
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht'
    exact hi (Finset.mem_powerset.mp ht (Finset.mem_insert_self i u))

omit [Fintype ι] in
/-- A sign flip at a coordinate fixes every polynomial supported away from it. -/
private theorem restrict_flip {i : ι} {s : Finset ι} (hi : i ∉ s)
    (a : Finset ι → ℝ) (x : SignCube ι) :
    restrictPolynomial s a (Function.update x i (!x i)) = restrictPolynomial s a x := by
  apply Finset.sum_congr rfl
  intro t ht
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (by intro h; subst j; exact hi (Finset.mem_powerset.mp ht hj))]

omit [Fintype ι] in
/-- Adding one coordinate gives two restrictions with opposite odd parts. -/
private theorem restrict_insert {i : ι} {s : Finset ι} (hi : i ∉ s)
    (a : Finset ι → ℝ) (x : SignCube ι) :
    restrictPolynomial (insert i s) a x =
      restrictPolynomial s a x + boolSign (x i) *
        restrictPolynomial s (fun t => a (insert i t)) x := by
  unfold restrictPolynomial
  rw [sum_subsets_insert hi, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [character, Finset.prod_insert (fun h => hi (Finset.mem_powerset.mp ht h)), ← character]
  ring

omit [Fintype ι] in
/-- The energy of the odd restriction picks up a factor of five. -/
private theorem energy_insert {i : ι} {s : Finset ι} (hi : i ∉ s) (a : Finset ι → ℝ) :
    weightedEnergy (insert i s) a =
      weightedEnergy s a + 5 * weightedEnergy s (fun t => a (insert i t)) := by
  unfold weightedEnergy
  rw [sum_subsets_insert hi, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.card_insert_of_notMem (fun h => hi (Finset.mem_powerset.mp ht h)), pow_succ]
  ring

/-- Flipping a single coordinate preserves counting measure on the cube. -/
private def flipSign (i : ι) : SignCube ι ≃ SignCube ι where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  right_inv x := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]

/-- The two-point step and mixed moment bounds tensorize over the polynomial support. -/
private theorem restrict_sixth (s : Finset ι) (a : Finset ι → ℝ) :
    uniformMean (fun x => restrictPolynomial s a x ^ 6) ≤ weightedEnergy s a ^ 3 := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    simp [restrictPolynomial, character, weightedEnergy, uniformMean]
    exact le_of_eq (by ring)
  | @insert i s hi ih =>
    let f := restrictPolynomial s a
    let g := restrictPolynomial s (fun t => a (insert i t))
    let A := weightedEnergy s a
    let B := weightedEnergy s (fun t => a (insert i t))
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
    have hsplit : uniformMean (fun x => restrictPolynomial (insert i s) a x ^ 6) =
        uniformMean (fun x => f x ^ 6) +
          15 * uniformMean (fun x => f x ^ 4 * g x ^ 2) +
          15 * uniformMean (fun x => g x ^ 4 * f x ^ 2) +
          uniformMean (fun x => g x ^ 6) := by
      let p := fun x => restrictPolynomial (insert i s) a x ^ 6
      have hp : ∑ x, p (flipSign i x) = ∑ x, p x := Equiv.sum_comp (flipSign i) p
      calc
        uniformMean p = uniformMean (fun x => (p x + p (flipSign i x)) / 2) := by
          simp only [uniformMean, ← Finset.sum_div, Finset.sum_add_distrib, hp]
          ring
        _ = _ := by
          have hpoint (x : SignCube ι) : (p x + p (flipSign i x)) / 2 =
              f x ^ 6 + 15 * (f x ^ 4 * g x ^ 2) + 15 * (g x ^ 4 * f x ^ 2) + g x ^ 6 := by
            simp only [p, restrict_insert hi]
            change ((f x + boolSign (x i) * g x) ^ 6 +
              (restrictPolynomial s a (Function.update x i (!x i)) +
                boolSign ((Function.update x i (!x i)) i) *
                  restrictPolynomial s (fun t => a (insert i t)) (Function.update x i (!x i))) ^ 6) / 2 = _
            rw [restrict_flip hi, restrict_flip hi, Function.update_self]
            change ((f x + boolSign (x i) * g x) ^ 6 +
              (f x + boolSign (!x i) * g x) ^ 6) / 2 = _
            cases x i <;> simp [boolSign] <;> ring
          simp only [hpoint, uniformMean, Finset.sum_add_distrib, ← Finset.mul_sum,
            add_div, mul_div_assoc]
    rw [hsplit, energy_insert hi]
    change _ ≤ (A + 5 * B) ^ 3
    calc
      _ ≤ A ^ 3 + 15 * (A ^ 2 * B) + 15 * (B ^ 2 * A) + B ^ 3 := by
        gcongr
        · exact ih a
        · exact mixed_sixth f g hB (ih a) (ih _)
        · exact mixed_sixth g f hA (ih _) (ih a)
        · exact ih _
      _ ≤ _ := by nlinarith [mul_nonneg hA (sq_nonneg B), pow_nonneg hB 3]

/-- The sixth moment is at most the cube of the Fourier energy weighted by `5^|S|`. -/
theorem sixthMoment_le_weightedEnergy (f : SignCube ι → ℝ) :
    uniformMean (fun x => f x ^ 6) ≤ (∑ s, 5 ^ s.card * coefficient f s ^ 2) ^ 3 := by
  classical
  have he (x : SignCube ι) : restrictPolynomial Finset.univ (coefficient f) x = f x := by
    rw [restrictPolynomial, Finset.powerset_univ]
    exact evaluate_coefficient f x
  simpa [he, weightedEnergy, Finset.powerset_univ] using restrict_sixth Finset.univ (coefficient f)

/-- A degree-`d` polynomial has sixth moment bounded by `5^(3d)` times the cube of its mean square. -/
theorem sixthMoment_le_of_degree (f : SignCube ι → ℝ) {d : ℕ}
    (hdegree : ∀ s : Finset ι, d < s.card → coefficient f s = 0) :
    uniformMean (fun x => f x ^ 6) ≤ (5 ^ d * uniformMean (fun x => f x ^ 2)) ^ 3 := by
  apply (sixthMoment_le_weightedEnergy f).trans
  apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
  rw [parseval, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  by_cases h : s.card ≤ d
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) h)
      (sq_nonneg _)
  · simp [hdegree s (lt_of_not_ge h)]

/-- The root mean square is controlled by the absolute first moment and the polynomial degree. -/
theorem meanSquare_le_absMean_sq (f : SignCube ι → ℝ) {d : ℕ}
    (hdegree : ∀ s : Finset ι, d < s.card → coefficient f s = 0) :
    uniformMean (fun x => f x ^ 2) ≤
      ((5 : ℝ) ^ d) ^ 3 * uniformMean (fun x => |f x|) ^ 2 := by
  let a := uniformMean (fun x => |f x|)
  let b := uniformMean (fun x => f x ^ 2)
  let c := uniformMean (fun x => |f x| ^ 3)
  let k : ℝ := (5 ^ d) ^ 3
  have ha : 0 ≤ a := average_nonneg fun _ => abs_nonneg _
  have hb : 0 ≤ b := average_nonneg fun _ => sq_nonneg _
  have h₁ : b ^ 2 ≤ a * c := by
    have hleft (x : SignCube ι) : Real.sqrt |f x| * (Real.sqrt |f x| * |f x|) = f x ^ 2 := by
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt (abs_nonneg _), ← pow_two, sq_abs]
    have hright (x : SignCube ι) : (Real.sqrt |f x| * |f x|) ^ 2 = |f x| ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    simpa only [a, b, c, hleft, hright, Real.sq_sqrt (abs_nonneg _)] using
      average_cs (fun x => Real.sqrt |f x|) (fun x => Real.sqrt |f x| * |f x|)
  have h₂ : c ^ 2 ≤ k * b ^ 3 := by
    calc
      c ^ 2 ≤ uniformMean (fun x => f x ^ 6) := by
        have hone : uniformMean (fun _ : SignCube ι => (1 : ℝ)) = 1 := by
          simp [uniformMean]
        have hsix (x : SignCube ι) : (|f x| ^ 3) ^ 2 = f x ^ 6 := by
          rw [show (|f x| ^ 3) ^ 2 = (|f x| ^ 2) ^ 3 by ring, sq_abs]
          ring
        rw [← congrArg uniformMean (funext hsix)]
        simpa only [c, mul_one, one_pow, hone] using
          average_cs (fun x => |f x| ^ 3) (fun _ => 1)
      _ ≤ k * b ^ 3 := by
        simpa [k, b, mul_pow] using sixthMoment_le_of_degree f hdegree
  by_cases hz : b = 0
  · change b ≤ k * a ^ 2
    rw [hz]
    positivity
  · have hp : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
    change b ≤ k * a ^ 2
    apply le_of_mul_le_mul_right _ (show 0 < b ^ 3 by positivity)
    calc
      b * b ^ 3 = (b ^ 2) ^ 2 := by ring
      _ ≤ (a * c) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₁ _
      _ ≤ k * a ^ 2 * b ^ 3 := by
        rw [mul_pow, mul_comm k, mul_assoc]
        exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)

/-- The uniform fraction of assignments reaching a real threshold. -/
noncomputable def thresholdFraction {α : Type*} [Fintype α] (f : α → ℝ) (t : ℝ) : ℝ :=
  uniformMean (fun x => if t ≤ f x then 1 else 0)

/-- A threshold within a quarter of the centered absolute moment has a positive mass bound.
The statement includes zero variance and constant functions. -/
theorem quarter_absMean_sq_le_fraction_mul_variance (f : SignCube ι → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hthreshold : t ≤ uniformMean (fun x => |f x - uniformMean f|) / 4) :
    (uniformMean (fun x => |f x - uniformMean f|) / 4) ^ 2 ≤
      thresholdFraction f (uniformMean f + t) * uniformVariance f := by
  classical
  let g := fun x => f x - uniformMean f
  let I := fun x => if uniformMean f + t ≤ f x then (1 : ℝ) else 0
  have hmean : uniformMean g = 0 := by
    have hcard : (Fintype.card (SignCube ι) : ℝ) ≠ 0 := by
      rw [card_signCube]
      positivity
    simp only [g, uniformMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hcard, sub_self]
  have hpositive : uniformMean (fun x => max (g x) 0) =
      uniformMean (fun x => |g x|) / 2 := by
    have hp (x : SignCube ι) : max (g x) 0 = (|g x| + g x) / 2 := by
      rcases le_total 0 (g x) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    simp only [hp, uniformMean, ← Finset.sum_div, Finset.sum_add_distrib, add_div]
    rw [div_right_comm (∑ x, |g x|) (2 : ℝ), div_right_comm (∑ x, g x) (2 : ℝ)]
    change uniformMean (fun x => |g x|) / 2 + uniformMean g / 2 = _
    rw [hmean, zero_div, add_zero]
    rfl
  have hpart : uniformMean (fun x => max (g x) 0) ≤
      t + uniformMean (fun x => I x * g x) := by
    calc
      _ ≤ uniformMean (fun x => t + I x * g x) := by
        apply average_mono
        intro x
        dsimp [I]
        split_ifs with h
        · have hnonneg : 0 ≤ g x := by dsimp [g]; linarith
          rw [max_eq_left hnonneg, one_mul]
          linarith
        · have hsmall : g x ≤ t := by dsimp [g]; linarith
          simp only [zero_mul, add_zero]
          exact max_le hsmall ht
      _ = _ := by
        simp [uniformMean, Finset.sum_add_distrib, add_div]
  have hle : uniformMean (fun x => |g x|) / 4 ≤ uniformMean (fun x => I x * g x) := by
    rw [hpositive] at hpart
    have htg : t ≤ uniformMean (fun x => |g x|) / 4 := hthreshold
    linarith only [hpart, htg]
  have hI (x : SignCube ι) : I x ^ 2 = I x := by
    dsimp [I]
    split_ifs <;> norm_num
  exact (pow_le_pow_left₀ (div_nonneg (average_nonneg fun _ => abs_nonneg _) (by norm_num))
    hle 2).trans (by simpa [hI, thresholdFraction, uniformVariance, I, g] using average_cs I g)

/-- A nonconstant degree-`d` polynomial reaches a positive threshold above its mean
on at least `1 / (16 * 5^(3d))` of the cube. -/
theorem fraction_above_mean_ge_of_degree (f : SignCube ι → ℝ) {d : ℕ}
    (hdegree : ∀ s : Finset ι, d < s.card → coefficient f s = 0)
    (hvariance : 0 < uniformVariance f) :
    1 / (16 * ((5 : ℝ) ^ d) ^ 3) ≤
      thresholdFraction f
        (uniformMean f + uniformMean (fun x => |f x - uniformMean f|) / 4) := by
  let g := fun x => f x - uniformMean f
  let a := uniformMean (fun x => |g x|)
  let k : ℝ := (5 ^ d) ^ 3
  have hk : 0 < k := by dsimp [k]; positivity
  have ha : 0 ≤ a := average_nonneg fun _ => abs_nonneg _
  have hL : uniformVariance f ≤ k * a ^ 2 := by
    apply meanSquare_le_absMean_sq (d := d) g
    intro s hs
    rw [show g = fun x => f x - uniformMean f from rfl, coefficient_centered]
    split_ifs
    · rfl
    · exact hdegree s hs
  have hmass := quarter_absMean_sq_le_fraction_mul_variance f
    (t := a / 4) (by positivity) le_rfl
  change (a / 4) ^ 2 ≤ thresholdFraction f (uniformMean f + a / 4) * uniformVariance f at hmass
  change 1 / (16 * k) ≤ thresholdFraction f (uniformMean f + a / 4)
  apply (div_le_iff₀ (by positivity : 0 < 16 * k)).mpr
  apply le_of_mul_le_mul_right _ hvariance
  calc
    1 * uniformVariance f ≤ k * a ^ 2 := by simpa using hL
    _ = (16 * k) * (a / 4) ^ 2 := by ring
    _ ≤ (16 * k) *
        (thresholdFraction f (uniformMean f + a / 4) * uniformVariance f) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

end Qatlib.Foundations.BooleanFourier.Hypercontract
