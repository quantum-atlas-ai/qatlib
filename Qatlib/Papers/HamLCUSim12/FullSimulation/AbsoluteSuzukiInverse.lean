/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamLCUSim12.FullSimulation.ShiftedSuzuki
public import Qatlib.Papers.HamLCUSim12.FullSimulation.Lemma10Inverse
public import Qatlib.Concepts.Linear.Access.BlockEncoding.Postselection

@[expose] public section

/-!
# Inverting the absolute-weight Suzuki map

Equation (53) of [ChildsWiebe2012] assigns positive weights to the Suzuki
words of Definition 1 and normalizes the result on each input. Lemma 10
bounds the effect of applying this map at opposite times.

The scaled node words at either time agree with their common exponential
through degree `2k`. At each node the two times cancel exactly. Centering
the weighted inverse identity therefore leaves a product of two small
errors. The resulting quadratic bound survives normalization and gives
Eq. (55) for every positive order and every separated terminal node.

This calculation concerns the map defined by Eq. (53). Whether a failed
subtraction implements that map is a separate question.

## References

* [Childs and Wiebe, 2012][ChildsWiebe2012], arXiv:1202.5822v1, pp. 4–5, 11–12.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Papers.HamLCUSim12.Multiproduct
open Qatlib.Papers.HamLCUSim12.MultiproductFormula
open Qatlib.Papers.HamLCUSim12.FullSimulation.Lemma10Inverse
open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Qatlib.Papers.HamLCUSim12.FullSimulation.AbsoluteSuzukiInverse

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ## Averaging inverse pairs -/

private theorem mean_norm_bound {J : Type} [Fintype J] (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1) (A : J → Matrix I I ℂ) {d : ℝ}
    (ha : ∀ j, ‖A j‖ ≤ d) :
    ‖∑ j, p j • A j‖ ≤ d := by
  calc
    _ ≤ ∑ j, ‖p j • A j‖ := norm_sum_le _ _
    _ ≤ ∑ j, p j * d := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp j)]
      exact mul_le_mul_of_nonneg_left (ha j) (hp j)
    _ = d := by rw [← Finset.sum_mul, ht, one_mul]

/-- Each `B j` is a left inverse of `A j`. If each family lies within
distance `d` of a common matrix, the product of their two convex averages
has defect at most `2 d²`. No commutation of different nodes is needed. -/
theorem convex_inverse_defect {J : Type} [Fintype J] (p : J → ℝ)
    (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1) (A B : J → Matrix I I ℂ)
    (X Y : Matrix I I ℂ) (hinv : ∀ j, B j * A j = 1)
    {d : ℝ} (hd : 0 ≤ d) (ha : ∀ j, ‖A j - X‖ ≤ d) (hb : ∀ j, ‖B j - Y‖ ≤ d) :
    ‖(∑ j, p j • B j) * (∑ j, p j • A j) - 1‖ ≤ 2*d^2 := by
  let T := ∑ j, p j • B j
  have center (Z : Matrix I I ℂ) :
      ∑ j, p j • (B j - Z) = T - Z := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ht, one_smul, T]
  have hmean : ‖T - Y‖ ≤ d := by
    rw [← center]
    exact mean_norm_bound p hp ht _ hb
  have hB (j : J) : ‖B j - T‖ ≤ 2*d := by
    apply (norm_sub_le_norm_sub_add_norm_sub (B j) Y T).trans
    rw [norm_sub_rev Y T, two_mul]
    exact add_le_add (hb j) hmean
  have hz : ∑ j, p j • ((B j - T) * X) = 0 := by
    simp_rw [← Matrix.smul_mul]
    rw [← Finset.sum_mul, center, sub_self, zero_mul]
  have hid : ∑ j, p j • ((B j - T) * (A j - X)) = 1 - T * (∑ j, p j • A j) := by
    simp_rw [mul_sub, smul_sub]
    rw [Finset.sum_sub_distrib, hz, sub_zero]
    simp only [sub_mul, hinv, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ht,
      one_smul, ← Matrix.mul_smul, ← Finset.mul_sum]
  change ‖T * _ - 1‖ ≤ _
  rw [norm_sub_rev, ← hid]
  refine mean_norm_bound p hp ht _ (fun j => ?_)
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul (hB j) (ha j) (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-! ## Simultaneous Taylor bounds for every subdivision -/

private theorem mass_bounds (hs : List (Matrix I I ℂ)) {h : ℝ} (hh : ∀ A ∈ hs, ‖A‖ ≤ h) :
    ‖hs.sum‖ ≤ suzukiMass hs ∧ suzukiMass hs ≤ hs.length * h := by
  induction hs with
  | nil => simp [suzukiMass]
  | cons A xs ih =>
    obtain ⟨h₀, h₁⟩ := ih (fun B hB => hh B (List.mem_cons_of_mem _ hB))
    refine ⟨(norm_add_le A xs.sum).trans (add_le_add le_rfl h₀), ?_⟩
    simp only [suzukiMass, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (add_le_add (hh A (List.mem_cons_self ..)) h₁).trans_eq (by ring)

private theorem half_tail {k : ℕ} (hk : 1 ≤ k) {x a : ℝ}
    (ha : 0 ≤ a) (hax : a ≤ x) (hx : x ≤ 1/4) :
    Real.exp a * a ^ (2*k+1) / ((2*k+1).factorial : ℝ) ≤ x^(2*k+1) / 2 := by
  have hf : (4 : ℝ) ≤ ((2*k+1).factorial : ℝ) := by
    have hh : 4 ≤ (2*k+1).factorial :=
      (by decide : 4 ≤ Nat.factorial 3).trans (Nat.factorial_le (by omega))
    exact_mod_cast hh
  have he : Real.exp a ≤ 2 := by
    refine (Real.exp_le_exp.mpr (show a ≤ 1/2 by linarith)).trans ?_
    convert Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1) using 1
    norm_num
  have hx₀ := ha.trans hax
  calc
    _ ≤ 2 * x^(2*k+1) / ((2*k+1).factorial : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul he (pow_le_pow_left₀ ha hax _) (by positivity) (by norm_num)) (by positivity)
    _ ≤ 2 * x^(2*k+1) / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hf
    _ = _ := by ring

/-- With `x = k (5/3)^(k−1) m h |t| ≤ 1/4`, every positive subdivision of
the recursive Suzuki word is within `x^(2k+1)` of the common exponential. -/
theorem node_error (hs : List (Matrix I I ℂ)) {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n)
    {h : ℝ} (hh : ∀ A ∈ hs, ‖A‖ ≤ h) (t : ℝ) {x : ℝ}
    (hscale : k * (5/3 : ℝ)^(k-1) * (hs.length * h) * |t| ≤ x) (hx : x ≤ 1/4) :
    ‖suzukiNode hs (k-1) n t - NormedSpace.exp (t • hs.sum)‖ ≤ x^(2*k+1) := by
  have hnode := suzukiNode_defect_family_expansion hs (k-1) 0 n hn t
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, subdivisionTail,
    Nat.add_zero, Nat.sub_add_cancel hk] at hnode
  obtain ⟨h₀, h₁⟩ := mass_bounds hs hh
  have hr := recursive_mass_bound hs (k - 1)
  rw [show ((↑(k - 1) : ℝ) + 1) = (k : ℝ) by exact_mod_cast Nat.sub_add_cancel hk] at hr
  have hv : |t| * suzukiMass (recursiveSuzukiGenerators hs (k-1)) ≤ x := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (hr.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))) (abs_nonneg _)).trans hscale
  have hi : |t| * ‖hs.sum‖ ≤ x := by
    have hfac : 1 ≤ (k : ℝ) * (5/3 : ℝ)^(k-1) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (one_le_pow₀ (by norm_num))
    have hm := le_mul_of_one_le_left ((general_trotter_mass_nonneg hs).trans h₁) hfac
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (h₀.trans (h₁.trans hm)) (abs_nonneg _)).trans hscale
  have hw := half_tail hk (mul_nonneg (abs_nonneg _) (general_trotter_mass_nonneg _)) hv hx
  have hu := half_tail hk (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hi hx
  exact hnode.trans ((add_le_add hw hu).trans_eq (by ring))

/-! ## The absolute weights of Definition 1 -/

/-- The numerator matrix in Eq. (53). The original coefficients are used
in absolute value, with the step counts `1, …, k, N`. -/
def numerator (hs : List (Matrix I I ℂ)) (k N : ℕ) (t : ℝ) : Matrix I I ℂ :=
  multiproductOp hs (k-1) (fun q => |mCoeff k N q|) (multiproductSteps k N) t

/-- The action of Eq. (53) on a state. Conditioning on the whole coordinate
set divides the vector by its Euclidean norm. -/
def correction (hs : List (Matrix I I ℂ)) (k N : ℕ) (t : ℝ) (ψ : QState I) : QState I :=
  PostMeasure (numerator hs k N t *ᵥ ψ) Finset.univ

/-- Explicit division by the Euclidean norm in Eq. (53). The small-time
estimate below proves that both denominators in the composition are positive. -/
theorem correction_eq (hs : List (Matrix I I ℂ)) (k N : ℕ) (t : ℝ) (ψ : QState I) :
    correction hs k N t ψ =
      ‖stateVector (numerator hs k N t *ᵥ ψ)‖⁻¹ • (numerator hs k N t *ᵥ ψ) :=
  postMeasure_univ_eq_smul _

private def mass (k N : ℕ) := ∑ q, |mCoeff k N q|

private theorem mass_pos {k N : ℕ} (hN : k < N) : 0 < mass k N := by
  have hsep : NodesDistinct k N := by
    intro q hq
    exact_mod_cast (show N ≠ q.val + 1 by omega)
  have hsum := (multiproductMoment k N (by exact_mod_cast (show 0 < N by omega)) hsep).1
  apply lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
  rw [← hsum]
  exact Finset.sum_le_sum fun q _ => le_abs_self _

/-- The convex average obtained by dividing the numerator by the sum of
the absolute coefficients. This positive scale cancels on normalization. -/
def average (hs : List (Matrix I I ℂ)) (k N : ℕ) (t : ℝ) : Matrix I I ℂ :=
  (∑ q, |mCoeff k N q|)⁻¹ • numerator hs k N t

private theorem average_eq (hs : List (Matrix I I ℂ)) (k N : ℕ) (t : ℝ) :
    average hs k N t = ∑ q, ((mass k N)⁻¹ * |mCoeff k N q|) •
      suzukiNode hs (k-1) (multiproductSteps k N q) t := by
  simp only [average, numerator, multiproductOp, Finset.smul_sum, smul_smul, mass]

/-- The actual normalized absolute weights give quadratic inverse error
for all integer orders `k ≥ 1` and all separated integer terminal nodes. -/
theorem average_inverse_defect (hs : List (Matrix I I ℂ)) {k N : ℕ}
    (hk : 1 ≤ k) (hN : k < N) {h : ℝ} (hh : ∀ A ∈ hs, ‖A‖ ≤ h) (t : ℝ) {x : ℝ}
    (hscale : k * (5/3 : ℝ)^(k-1) * (hs.length * h) * |t| ≤ x) (hx : x ≤ 1/4) :
    ‖average hs k N (-t) * average hs k N t - 1‖ ≤ 2 * (x^(2*k+1))^2 := by
  let p := fun q => (mass k N)⁻¹ * |mCoeff k N q|
  have hm := mass_pos hN
  have hp : ∀ q, 0 ≤ p q := by intro q; unfold p; positivity
  have hsum : ∑ q, p q = 1 := by
    unfold p
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hm.ne'
  have hn (q : Fin (k+1)) : 0 < multiproductSteps k N q := by
    unfold multiproductSteps
    split <;> omega
  have hmass := (general_trotter_mass_nonneg hs).trans (mass_bounds hs hh).2
  have hx₀ : 0 ≤ x := le_trans (by positivity) hscale
  rw [average_eq, average_eq]
  refine convex_inverse_defect p hp hsum _ _ (NormedSpace.exp (t • hs.sum))
    (NormedSpace.exp (-t • hs.sum)) (fun q => suzukiNode_neg_time hs (k-1) _ t)
    (by positivity) (fun q => node_error hs hk (hn q) hh t hscale hx) ?_
  intro q
  exact node_error hs hk (hn q) hh (-t) (by rwa [abs_neg]) hx

private theorem normalized_average (hs : List (Matrix I I ℂ)) {k N : ℕ}
    (hN : k < N) (t : ℝ) (ψ : QState I) :
    PostMeasure (average hs k N t *ᵥ ψ) Finset.univ = correction hs k N t ψ := by
  have he : stateVector (PostMeasure (average hs k N t *ᵥ ψ) Finset.univ) =
      stateVector (correction hs k N t ψ) := by
    rw [correction, stateVector_postMeasure_univ, stateVector_postMeasure_univ, average,
      Matrix.smul_mulVec]
    exact NormedSpace.normalize_smul_of_pos (inv_pos.mpr (mass_pos hN))
      (stateVector (numerator hs k N t *ᵥ ψ))
  exact congrArg WithLp.ofLp he

/-! ## State-dependent normalization -/

private theorem normalized_pair (A B : Matrix I I ℂ) {ν : ℝ}
    (herr : ‖B * A - 1‖ ≤ ν) (hν : ν < 1) (ψ : QState I) (hψ : Normalized ψ) :
    let φ := PostMeasure (A *ᵥ ψ) Finset.univ
    let ω := PostMeasure (B *ᵥ φ) Finset.univ
    Normalized φ ∧ Normalized ω ∧ ‖stateVector ψ - stateVector ω‖ ≤ 2 * ν := by
  have hu := (normalized_iff_stateVector_norm _).mp hψ
  have hz : ‖stateVector (B *ᵥ A *ᵥ ψ) - stateVector ψ‖ ≤ ν := by
    have h := stateVector_mulVec_norm_le (B * A - 1) ψ
    rw [hu, mul_one, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h
    exact h.trans herr
  have hne : stateVector (B *ᵥ A *ᵥ ψ) ≠ 0 := by
    intro he
    rw [he, zero_sub, norm_neg, hu] at hz
    exact hν.not_ge hz
  have ha : stateVector (A *ᵥ ψ) ≠ 0 := by
    intro he
    apply hne
    rw [(stateVector_eq_zero_iff _).mp he, Matrix.mulVec_zero]
    rfl
  have he : stateVector (PostMeasure (B *ᵥ PostMeasure (A *ᵥ ψ) Finset.univ) Finset.univ) =
      NormedSpace.normalize (stateVector (B *ᵥ A *ᵥ ψ)) := by
    rw [stateVector_postMeasure_univ, postMeasure_univ_eq_smul, Matrix.mulVec_smul]
    exact NormedSpace.normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr ha))
      (stateVector (B *ᵥ A *ᵥ ψ))
  dsimp only
  rw [normalized_iff_stateVector_norm, normalized_iff_stateVector_norm, he,
    stateVector_postMeasure_univ]
  exact ⟨NormedSpace.norm_normalize ha, NormedSpace.norm_normalize hne,
    norm_div_two _ _ ν hu hz hν⟩

private theorem denominator_pos {v : QState I} (hn : Normalized (PostMeasure v Finset.univ)) :
    0 < ‖stateVector v‖ := by
  have h := (normalized_iff_stateVector_norm _).mp hn
  rw [stateVector_postMeasure_univ] at h
  apply norm_pos_iff.mpr
  intro he
  rw [(NormedSpace.normalize_eq_zero_iff _).mpr he, norm_zero] at h
  exact zero_ne_one h

private theorem final_bound (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    2 * (2 * (x^(2*k+1))^2) ≤ (2*x)^(4*k+2) := by
  have h : (4 : ℝ) ≤ 2^(4*k+2) := by
    rw [show (4 : ℝ) = 2^2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (pow_nonneg hx _))
  rw [show 4*k+2 = (2*k+1)*2 by omega, pow_mul]
  ring_nf
  exact le_rfl

/-- Both applications of Eq. (53) have positive denominators and produce
unit vectors. The normalized composition satisfies Eq. (55) with the
original absolute coefficients for any separated terminal node. -/
theorem inverse_defect (hs : List (Matrix I I ℂ)) {k N : ℕ} (hk : 1 ≤ k) (hN : k < N)
    {h : ℝ} (hh : ∀ A ∈ hs, ‖A‖ ≤ h) (t : ℝ)
    (hsmall : 2 * hs.length * k * (5/3 : ℝ)^(k-1) * h * |t| ≤ 1/2)
    (ψ : QState I) (hψ : Normalized ψ) :
    let φ := correction hs k N t ψ
    let ω := correction hs k N (-t) φ
    0 < ‖stateVector (numerator hs k N t *ᵥ ψ)‖ ∧
    0 < ‖stateVector (numerator hs k N (-t) *ᵥ φ)‖ ∧
    Normalized φ ∧ Normalized ω ∧
    ‖stateVector ψ - stateVector ω‖ ≤
      (2 * hs.length * k * (5/3 : ℝ)^(k-1) * h * |t|)^(4*k+2) := by
  let x := k * (5/3 : ℝ)^(k-1) * (hs.length * h) * |t|
  have he : 2 * hs.length * k * (5/3 : ℝ)^(k-1) * h * |t| = 2*x := by
    dsimp [x]
    ring
  rw [he] at hsmall
  have hmass := (general_trotter_mass_nonneg hs).trans (mass_bounds hs hh).2
  have hx₀ : 0 ≤ x := by dsimp [x]; positivity
  have hx : x ≤ 1/4 := by linarith
  have hd : x^(2*k+1) ≤ x := pow_le_of_le_one hx₀ (by linarith) (by omega)
  have hν : 2 * (x^(2*k+1))^2 < 1 := by
    have hsq := pow_le_pow_left₀ (pow_nonneg hx₀ _) (hd.trans hx) 2
    linarith
  have herr := average_inverse_defect hs hk hN hh t le_rfl hx
  have hn := normalized_pair _ _ herr hν ψ hψ
  dsimp only at hn ⊢
  rw [normalized_average hs hN t, normalized_average hs hN (-t)] at hn
  rw [he]
  exact ⟨denominator_pos hn.1, denominator_pos hn.2.1, hn.1, hn.2.1,
    hn.2.2.trans (final_bound k hx₀)⟩

private theorem generator_bound (H : List (Matrix I I ℂ)) {h : ℝ} (hh : ∀ A ∈ H, ‖A‖ ≤ h) :
    ∀ A ∈ H.map (fun B => (-Complex.I) • B), ‖A‖ ≤ h := by
  intro A ha
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha
  simpa [norm_smul] using hh B hB

/-- Lemma 10 for the evolution generators `−i Hⱼ` and `m = H.length`,
acting on every normalized state. The proof only needs bounds on the
norms of the terms, so in particular it applies to Hermitian inputs.
The terminal step count `N` of Eq. (16) can be any integer above `k`. -/
theorem lemma10 (H : List (Matrix I I ℂ)) {k N : ℕ} (hk : 1 ≤ k) (hN : k < N)
    {h t : ℝ} (hh : ∀ A ∈ H, ‖A‖ ≤ h) (ht : 0 ≤ t)
    (hsmall : 2 * H.length * k * (5/3 : ℝ)^(k-1) * h * t ≤ 1/2)
    (ψ : QState I) (hψ : Normalized ψ) :
    let E := correction (H.map fun A => (-Complex.I) • A) k N
    ‖stateVector ψ - stateVector (E (-t) (E t ψ))‖ ≤
      (2 * H.length * k * (5/3 : ℝ)^(k-1) * h * t)^(4*k+2) := by
  let hs := H.map fun A => (-Complex.I) • A
  have hb := generator_bound H hh
  have hlength : hs.length = H.length := List.length_map _
  have hm : 2 * hs.length * k * (5/3 : ℝ)^(k-1) * h * |t| ≤ 1/2 := by
    rwa [hlength, abs_of_nonneg ht]
  have he := (inverse_defect hs hk hN hb t hm ψ hψ).2.2.2.2
  rw [hlength, abs_of_nonneg ht] at he
  exact he

/-! ## The maximum over normalized inputs -/

private def action (A : Matrix I I ℂ) (v : EuclideanSpace ℂ I) :=
  NormedSpace.normalize (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) A v)

private theorem action_eq (hs : List (Matrix I I ℂ)) (k N : ℕ) (t : ℝ) (ψ : QState I) :
    action (numerator hs k N t) (stateVector ψ) = stateVector (correction hs k N t ψ) := by
  rw [action, correction, stateVector_postMeasure_univ]
  exact congrArg NormedSpace.normalize (toEuclideanCLM_applyGate _ _)

private theorem action_continuous (A : Matrix I I ℂ) (ψ : QState I)
    (h : 0 < ‖stateVector (A *ᵥ ψ)‖) :
    ContinuousAt (action A) (stateVector ψ) := by
  have h₀ : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) A (stateVector ψ)‖ ≠ 0 := by
    change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) A (toEuclidean_fromVec ψ)‖ ≠ 0
    rw [toEuclideanCLM_applyGate]
    exact h.ne'
  have ha := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) A).continuous.continuousAt (x := stateVector ψ)
  exact (ha.norm.inv₀ h₀).smul ha

/-- The maximum in Eq. (55) is attained on every nonempty finite register.
Both normalizations are continuous on the relevant inputs since the
denominators were proved strictly positive in `inverse_defect`. -/
theorem lemma10_maximum [Nonempty I] (H : List (Matrix I I ℂ)) {k N : ℕ}
    (hk : 1 ≤ k) (hN : k < N) {h t : ℝ} (hh : ∀ A ∈ H, ‖A‖ ≤ h) (ht : 0 ≤ t)
    (hsmall : 2 * H.length * k * (5/3 : ℝ)^(k-1) * h * t ≤ 1/2) :
    let E := correction (H.map fun A => (-Complex.I) • A) k N
    let error := fun ψ : QState I => ‖stateVector ψ - stateVector (E (-t) (E t ψ))‖
    ∃ M : ℝ, IsGreatest (error '' {ψ | Normalized ψ}) M ∧
      M ≤ (2 * H.length * k * (5/3 : ℝ)^(k-1) * h * t)^(4*k+2) := by
  let hs := H.map fun A => (-Complex.I) • A
  let V := numerator hs k N
  let f := fun v : EuclideanSpace ℂ I => ‖v - action (V (-t)) (action (V t) v)‖
  have hm : 2 * hs.length * k * (5/3 : ℝ)^(k-1) * h * |t| ≤ 1/2 := by
    simpa only [hs, List.length_map, abs_of_nonneg ht] using hsmall
  have hnorm (v : EuclideanSpace ℂ I) (hv : v ∈ Metric.sphere 0 1) :
      Normalized (WithLp.ofLp v) := by
    rw [normalized_iff_stateVector_norm]
    simpa only [Metric.mem_sphere, dist_zero_right] using hv
  have hc : ContinuousOn f (Metric.sphere 0 1) := by
    intro v hv
    have hpos := inverse_defect hs hk hN (generator_bound H hh) t hm _ (hnorm v hv)
    have h₁ : ContinuousAt (action (V t)) v := action_continuous _ _ hpos.1
    have h₂ : ContinuousAt (action (V (-t))) (action (V t) v) := by
      have hw := action_continuous _ _ hpos.2.1
      rw [← action_eq] at hw
      exact hw
    exact (continuousAt_id.sub (h₂.comp h₁)).norm.continuousWithinAt
  obtain ⟨v, hv, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ I) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) hc
  have he (ψ : QState I) :
      f (stateVector ψ) =
        ‖stateVector ψ - stateVector (correction hs k N (-t) (correction hs k N t ψ))‖ := by
    simp only [f, V, action_eq]
  refine ⟨_, ⟨⟨WithLp.ofLp v, hnorm v hv, rfl⟩, ?_⟩, lemma10 H hk hN hh ht hsmall _ (hnorm v hv)⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  have hmem : stateVector ψ ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact (normalized_iff_stateVector_norm _).mp hψ
  exact (he ψ).symm.le.trans ((hmax hmem).trans_eq (he (WithLp.ofLp v)))

end Qatlib.Papers.HamLCUSim12.FullSimulation.AbsoluteSuzukiInverse
