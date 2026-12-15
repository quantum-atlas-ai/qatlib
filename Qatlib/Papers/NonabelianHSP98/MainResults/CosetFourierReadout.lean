/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NonabelianHSP98.MainResults.Theorem62
public import Qatlib.Concepts.Search.Finding.WalkFind.UniformThree.HiddenSubgroupOracle
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Fourier readout after a wreath-product coset measurement

Section 6 of [RoettelerBeth1998] describes two Fourier sample laws, according to whether the
measured left coset is represented by an element in the base subgroup. The additive value
oracle produces the conditional coset state with one query. The normalized binary Fourier
transform sends it to the corresponding orthogonal complement, with signs accounted for
explicitly. This module concerns Fourier sampling given the transform, before subgroup
generation and the transform's elementary-gate implementation.

[Fixed source, p. 12](https://arxiv.org/pdf/quant-ph/9812070v1#page=12).
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.HspRecovery.CyclicRecovery Qatlib.Concepts.WalkFind.UniformThree
open Qatlib.Papers.NonabelianHSP98.MainResults.WreathGroup
open Qatlib.Papers.NonabelianHSP98.MainResults.WreathGroup.Wreath
open Qatlib.Papers.NonabelianHSP98.MainResults.Pairing
open Qatlib.Papers.NonabelianHSP98.MainResults.Theorem62 (dft)
open Qatlib.Papers.NonabelianHSP98.MainResults.VectorModel
open Qatlib.Papers.NonabelianHSP98.MainResults.VectorModel.Counting
open Qatlib.Papers.NonabelianHSP98.MainResults.VectorModel.Orthogonal

namespace Qatlib.Papers.NonabelianHSP98.MainResults

variable {n : ℕ}

/-- The normalized uniform state on the left coset represented by `g`. -/
def wreathCosetState (U : Subgroup (Wreath n)) (g : Wreath n) : QState (Wreath n) :=
  fun x => if g⁻¹ * x ∈ U then (Real.sqrt (Fintype.card U) : ℂ)⁻¹ else 0

/-- The normalized transform using the paper's binary sign kernel. -/
def normalizedWreathDft (ψ : QState (Wreath n)) : QState (Wreath n) :=
  fun y => (Real.sqrt (Fintype.card (Wreath n)) : ℂ)⁻¹ * dft ψ y

/-- The Fourier coordinate is block-swapped when the coset representative lies outside the
base subgroup. -/
def cosetFrequency (g y : Wreath n) : Wreath n :=
  if g.a = 0 then y else swapFun y

/-- Translating an input multiplies the Fourier character by a fixed sign and may swap its
output blocks. This is the pairing form of the two cases in Section 6. -/
theorem mu_coset_translate (g x y : Wreath n) :
    mu (g * x) y = mu g y + mu x (cosetFrequency g y) := by
  have hswap : mu (swapFun x) y = mu x (swapFun y) := by
    simpa only [swapFun_swapFun] using mu_swapFun_swapFun x (swapFun y)
  rw [phi_mu (g * x), phi_mul]
  by_cases h : g.a = 0
  · rw [ite_eq_left h, cosetFrequency, ite_eq_left h, Orthogonal.dot_add_left,
      ← phi_mu, ← phi_mu]
  · rw [ite_eq_right h, cosetFrequency, ite_eq_right h, ← phi_swapFun, Orthogonal.dot_add_left,
      ← phi_mu, ← phi_mu, hswap]

/-- The sign character converts the sum of two binary phases to their product. -/
private theorem chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  rcases zmod2_eq_zero_or_one a with ha | ha <;>
    rcases zmod2_eq_zero_or_one b with hb | hb <;>
    simp [chi, ha, hb, show (1 : ZMod 2) + 1 = 0 by decide]

/-- The binary sign character always has unit norm. -/
private theorem chi_norm (a : ZMod 2) : ‖chi a‖ = 1 := by
  by_cases h : a = 0 <;> simp [chi, h]

/-- The character sum over any subgroup is its order on the orthogonal complement and zero
elsewhere. The proof includes subgroups of order one and two. -/
theorem wreath_subgroup_character_sum (U : Subgroup (Wreath n)) (y : Wreath n) :
    (∑ u : U, chi (mu (u : Wreath n) y)) = if y ∈ perpSub U then (Fintype.card U : ℂ) else 0 := by
  by_cases hy : y ∈ perpSub U
  · have hterm (u : U) : mu (u : Wreath n) y = 0 :=
      (mu_comm _ _).trans ((mem_perpSub.mp hy) u u.2)
    simp [hy, hterm, chi]
  · rw [ite_eq_right hy]
    have hnonzero : ∃ w ∈ phiSub U, dot (phi y) w ≠ 0 := by
      rw [mem_perpSub] at hy
      push Not at hy
      obtain ⟨u, hu, hmul⟩ := hy
      exact ⟨phi u, mem_phiSub.mpr hu, by simpa only [← phi_mu] using hmul⟩
    rw [Fintype.sum_equiv (phiSubEquiv U)
      (fun u : U => chi (mu (u : Wreath n) y))
      (fun w : phiSub U => chi (dot (phi y) (w : Vec n)))]
    · exact sum_chi_eq_zero (phiSub U) (phi y) hnonzero
    · intro u
      change chi (mu (u : Wreath n) y) = chi (dot (phi y) (phi u))
      rw [mu_comm, phi_mu]

/-- The transform of the coset state has constant amplitude magnitude on the translated
orthogonal complement, with the sign of the representative factored out. -/
theorem normalized_wreath_dft_coset {U : Subgroup (Wreath n)} (g y : Wreath n) :
    normalizedWreathDft (wreathCosetState U g) y =
      if cosetFrequency g y ∈ perpSub U then
        chi (mu g y) * ((Real.sqrt (Fintype.card U) : ℂ) /
          (Real.sqrt (Fintype.card (Wreath n)) : ℂ)) else 0 := by
  let a := (Real.sqrt (Fintype.card U) : ℂ)
  let b := (Real.sqrt (Fintype.card (Wreath n)) : ℂ)
  let z := cosetFrequency g y
  have hsum : (∑ x : Wreath n, chi (mu x y) * wreathCosetState U g x) =
      chi (mu g y) * ((∑ x : U, chi (mu (x : Wreath n) z)) * a⁻¹) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft g)
      (fun x : Wreath n => chi (mu x y) * wreathCosetState U g x)]
    change (∑ x : Wreath n, chi (mu (g * x) y) * wreathCosetState U g (g * x)) = _
    simp only [wreathCosetState, inv_mul_cancel_left]
    simp_rw [mu_coset_translate, chi_add, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter,
      Finset.sum_subtype (s := Finset.univ.filter (fun x : Wreath n => x ∈ U))
        (p := fun x : Wreath n => x ∈ U) (fun x => by simp), Finset.sum_mul]
  change b⁻¹ * (∑ x : Wreath n, chi (mu x y) * wreathCosetState U g x) = _
  rw [hsum, wreath_subgroup_character_sum]
  change b⁻¹ * (chi (mu g y) * ((if z ∈ perpSub U then (Fintype.card U : ℂ) else 0) * a⁻¹)) =
    if z ∈ perpSub U then chi (mu g y) * (a / b) else 0
  have ha : a ≠ 0 := by
    dsimp only [a]
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := U)))).ne'
  have hsquare : (Fintype.card U : ℂ) = a ^ 2 := by
    rw [show a ^ 2 = ((Real.sqrt (Fintype.card U : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl]
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_cast
  by_cases hz : z ∈ perpSub U
  · rw [ite_eq_left hz, ite_eq_left hz, hsquare, pow_two,
      mul_assoc a a a⁻¹, mul_inv_cancel₀ ha, mul_one, div_eq_mul_inv]
    ring
  · simp only [hz, ite_false, zero_mul, mul_zero]

/-- The conditional Fourier Born weight is the subgroup-to-group cardinality ratio for every
point in its (possibly swapped) orthogonal complement. -/
theorem wreath_coset_fourier_born (U : Subgroup (Wreath n)) (g y : Wreath n) :
    BornProb (normalizedWreathDft (wreathCosetState U g)) y =
      if cosetFrequency g y ∈ perpSub U then (Fintype.card U : ℝ) / Fintype.card (Wreath n)
      else 0 := by
  unfold BornProb
  rw [normalized_wreath_dft_coset]
  split_ifs
  · rw [norm_mul, chi_norm, one_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
  · simp

/-- The support of the subgroup Fourier law has the complementary cardinality. -/
theorem wreath_perp_card_mul (U : Subgroup (Wreath n)) :
    (Finset.univ.filter (fun y => y ∈ perpSub U)).card * Fintype.card U =
      Fintype.card (Wreath n) := by
  let W := phiSub U
  let Wp := blin.orthogonal W
  have hor (y : Wreath n) : y ∈ perpSub U ↔ phi y ∈ Wp := by
    rw [perpSub, phi_preimage_orth]
    change phi y ∈ orthV (W : Set (Vec n)) ↔ phi y ∈ Wp
    rw [orthV_eq_orthogonal]
    rfl
  have hp : (Finset.univ.filter (fun y => y ∈ perpSub U)).card = Fintype.card Wp := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv (phiEquiv n) hor)
  have hdim := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := blin (n := n)) W
  rw [(blin_nondegenerate (n := n)).ker_eq_bot, inf_bot_eq, finrank_bot, add_zero] at hdim
  rw [hp, ← card_phiSub U, Fintype.card_congr (phiEquiv n)]
  change Fintype.card Wp * Fintype.card W = Fintype.card (Vec n)
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Wp),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := W),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := Vec n), mul_comm, ← pow_add, hdim]

/-- Conditioning on either coset branch gives a normalized Fourier output. -/
theorem normalized_wreath_coset_fourier (U : Subgroup (Wreath n)) (g : Wreath n) :
    Normalized (normalizedWreathDft (wreathCosetState U g)) := by
  let e : Equiv.Perm (Wreath n) :=
    { toFun := cosetFrequency g
      invFun := cosetFrequency g
      left_inv := fun y => by by_cases h : g.a = 0 <;> simp [cosetFrequency, h]
      right_inv := fun y => by by_cases h : g.a = 0 <;> simp [cosetFrequency, h] }
  change ∑ y, BornProb (normalizedWreathDft (wreathCosetState U g)) y = 1
  simp_rw [wreath_coset_fourier_born]
  change (∑ y, if e y ∈ perpSub U then (Fintype.card U : ℝ) / Fintype.card (Wreath n)
    else 0) = 1
  rw [Equiv.sum_comp e (fun y : Wreath n => if y ∈ perpSub U then
      (Fintype.card U : ℝ) / Fintype.card (Wreath n) else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter (fun y => y ∈ perpSub U)).card : ℝ) *
      (Fintype.card U : ℝ) = Fintype.card (Wreath n) := by
    exact_mod_cast wreath_perp_card_mul U
  rw [← mul_div_assoc, hcard, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- A coset of `U` has exactly as many basis labels as `U`. -/
private theorem coset_fiber_card (U : Subgroup (Wreath n)) (g : Wreath n) :
    (Finset.univ.filter (fun x : Wreath n => g⁻¹ * x ∈ U)).card = Fintype.card U := by
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  exact
    { toFun := fun x => ⟨g⁻¹ * x, x.2⟩
      invFun := fun u => ⟨g * u, by simp⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun u => Subtype.ext (by simp) }

variable {R : Type} [Fintype R] [DecidableEq R] [AddCommGroup R]

/-- The oracle has one output label per left coset of the hidden subgroup. -/
def HidesWreathSubgroup (f : Wreath n → R) (U : Subgroup (Wreath n)) : Prop :=
  ∀ g x, f g = f x ↔ g⁻¹ * x ∈ U

/-- Every used label occurs with probability `|U|/|W_n|` after the uniform-input query. -/
theorem wreath_label_branch_weight (f : Wreath n → R) (U : Subgroup (Wreath n))
    (hf : HidesWreathSubgroup f U) (g : Wreath n) :
    MeasureProb (addOracleLabelBranch f (Uniform (Wreath n)) (f g)) Finset.univ =
      (Fintype.card U : ℝ) / Fintype.card (Wreath n) := by
  rw [measureProb_addOracleLabelBranch_univ, addOracle_label_weight]
  have hfilter : (Finset.univ.filter (fun x : Wreath n => f x = f g)) =
      Finset.univ.filter (fun x : Wreath n => g⁻¹ * x ∈ U) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact eq_comm.trans (hf g x)
  rw [hfilter]
  simp only [MeasureProb, BornProb, Uniform, Finset.sum_const, nsmul_eq_mul, coset_fiber_card,
    norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), div_eq_mul_inv]

/-- Conditioning on the measured label produces the normalized left-coset state used by the
Fourier step. -/
theorem conditional_wreath_coset (f : Wreath n → R) (U : Subgroup (Wreath n))
    (hf : HidesWreathSubgroup f U) (g : Wreath n) :
    ConditionalState (addOracleLabelBranch f (Uniform (Wreath n)) (f g)) =
      some (wreathCosetState U g) := by
  have hweight := wreath_label_branch_weight f U hf g
  have hU : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hG : (0 : ℝ) < Fintype.card (Wreath n) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : (0 : ℝ) < (Fintype.card U : ℝ) / Fintype.card (Wreath n) := div_pos hU hG
  unfold ConditionalState
  rw [hweight, ite_eq_left hpos]
  congr 1
  funext x
  change (Real.sqrt (MeasureProb (addOracleLabelBranch f (Uniform (Wreath n)) (f g))
    Finset.univ) : ℂ)⁻¹ * Collapse (addOracleLabelBranch f (Uniform (Wreath n)) (f g))
      Finset.univ x = _
  rw [hweight, collapse_apply, ite_eq_left (Finset.mem_univ x), addOracleLabelBranch_apply]
  by_cases hx : g⁻¹ * x ∈ U
  · rw [ite_eq_left ((hf g x).mpr hx), wreathCosetState, ite_eq_left hx,
      Real.sqrt_div hU.le, Complex.ofReal_div]
    have hu : (Real.sqrt (Fintype.card U : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hU).ne'
    have hg : (Real.sqrt (Fintype.card (Wreath n) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hG).ne'
    unfold Uniform
    field_simp
  · have hlabel : f g ≠ f x := fun h => hx ((hf g x).mp h)
    simp [wreathCosetState, hx, hlabel]

/-- One value-oracle query followed by measurement of a used label and the normalized Fourier
transform yields the stated Born weights for both branches of the wreath-product algorithm. -/
theorem wreath_sampling_one_query (f : Wreath n → R) (U : Subgroup (Wreath n))
    (hf : HidesWreathSubgroup f U) (g : Wreath n) :
    QueryCount ([Step.query] : Circuit (Wreath n × R)) = 1 ∧
    ∃ ψ, ConditionalState (addOracleLabelBranch f (Uniform (Wreath n)) (f g)) = some ψ ∧
      Normalized ψ ∧ Normalized (normalizedWreathDft ψ) ∧
      ∀ y, BornProb (normalizedWreathDft ψ) y =
        if cosetFrequency g y ∈ perpSub U then (Fintype.card U : ℝ) / Fintype.card (Wreath n)
        else 0 := by
  have hcoset := conditional_wreath_coset f U hf g
  exact ⟨rfl, wreathCosetState U g, hcoset, normalized_of_conditionalState_eq_some hcoset,
    normalized_wreath_coset_fourier U g, wreath_coset_fourier_born U g⟩

end Qatlib.Papers.NonabelianHSP98.MainResults
