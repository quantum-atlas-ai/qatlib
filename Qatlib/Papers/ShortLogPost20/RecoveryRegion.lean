/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Short discrete-log post-processing regions

The lattice and centred sample coordinates follow [Ekera2020Postprocessing],
Section 6 ([DOI](https://doi.org/10.1007/s10623-020-00783-2)).
We retain all measured pairs and the last coordinate which encodes the logarithm.
The determinant is exact. The geometric volume ratio in the paper is a heuristic
for the number of points. Here a strict radius restriction instead gives a
deterministic candidate bound on a bounded logarithm interval.
The coordinate box offers a computable scan of the short exponent interval.
The probability estimate uses the tail and endpoint masses as inputs.
Basis reduction and complete ball enumeration are supplied externally.
-/

namespace Qatlib.Papers.ShortLogPost20

open scoped BigOperators

/-- Sample coordinates together with the candidate logarithm. -/
abbrev Point (n : ℕ) := (Fin n → ℤ) × ℤ

/-- The row basis, with the sample row written last. -/
def rowBasis {n : ℕ} (j : Fin n → ℤ) (modulus : ℕ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℤ :=
  Matrix.fromBlocks (Matrix.diagonal fun _ => (modulus : ℤ)) 0 (fun _ i => j i) 1

/-- The block-triangular row basis has determinant equal to the modulus to the number
of sample coordinates. -/
theorem row_basis_det {n : ℕ} (j : Fin n → ℤ) (modulus : ℕ) :
    (rowBasis j modulus).det = (modulus : ℤ) ^ n := by
  calc
    _ = (Matrix.diagonal (fun _ : Fin n => (modulus : ℤ))).det *
        (1 : Matrix Unit Unit ℤ).det := Matrix.det_fromBlocks_zero₁₂ _ _ _
    _ = _ := by simp [Matrix.det_diagonal]

/-- Integer linear combinations of the sample row and the diagonal rows. -/
def latticeMap {n : ℕ} (j : Fin n → ℤ) (modulus : ℕ) : Point n →+ Point n where
  toFun p := (fun i => p.2 * j i + (modulus : ℤ) * p.1 i, p.2)
  map_zero' := by
    apply Prod.ext
    · funext i; simp
    · rfl
  map_add' a b := by
    apply Prod.ext
    · funext i
      change (a.2 + b.2) * j i + (modulus : ℤ) * (a.1 i + b.1 i) =
        a.2 * j i + modulus * a.1 i + (b.2 * j i + modulus * b.1 i)
      ring
    · rfl

/-- The integer lattice used in the simultaneous recovery procedure. -/
def sampleLattice {n : ℕ} (j : Fin n → ℤ) (modulus : ℕ) : AddSubgroup (Point n) :=
  (latticeMap j modulus).range

/-- The first coordinates of the enumeration centre, with last coordinate zero. -/
def centre {n : ℕ} (k : Fin n → ℤ) (scale modulus : ℕ) (i : Fin n) : ℤ :=
  (-(scale : ℤ) * k i).bmod modulus

/-- The signed argument of a measured pair. In the paper the scale is `2^m` and the
modulus is `2^(m+ℓ)`. -/
def argument {n : ℕ} (j k : Fin n → ℤ) (scale modulus : ℕ) (d : ℤ) (i : Fin n) : ℤ :=
  (d * j i + (scale : ℤ) * k i).bmod modulus

/-- Squared Euclidean distance to the paper's centre with last coordinate zero. -/
def distanceSq {n : ℕ} (v : Fin n → ℤ) (p : Point n) : ℤ :=
  (∑ i, (p.1 i - v i) ^ 2) + p.2 ^ 2

/-- The lattice point obtained by shifting the centre by the balanced arguments. -/
private def centredPoint {n : ℕ} (j k : Fin n → ℤ) (scale modulus : ℕ) (d : ℤ) : Point n :=
  (fun i => centre k scale modulus i + argument j k scale modulus d i, d)

/-- The centred point is constructed by an integer combination of the row basis. -/
private theorem centred_point_mem {n : ℕ} (j k : Fin n → ℤ) (scale modulus : ℕ) (d : ℤ) :
    centredPoint j k scale modulus d ∈ sampleLattice j modulus := by
  refine ⟨(fun i => -((-(scale : ℤ) * k i).bdiv modulus +
    (d * j i + (scale : ℤ) * k i).bdiv modulus), d), ?_⟩
  apply Prod.ext
  · funext i
    change d * j i + (modulus : ℤ) * (-((-(scale : ℤ) * k i).bdiv modulus +
      (d * j i + (scale : ℤ) * k i).bdiv modulus)) =
        centre k scale modulus i + argument j k scale modulus d i
    simp only [centre, argument, Int.bmod_eq_self_sub_mul_bdiv]
    ring
  · rfl

/-- The exact lattice point encoding `d` has squared distance equal to the sum of
squared centred arguments plus the squared final coordinate. -/
theorem exists_lattice_point_at_distance {n : ℕ} (j k : Fin n → ℤ)
    (scale modulus : ℕ) (d : ℤ) :
    ∃ p ∈ sampleLattice j modulus, p.2 = d ∧
      distanceSq (centre k scale modulus) p = (∑ i, argument j k scale modulus d i ^ 2) + d ^ 2 := by
  refine ⟨centredPoint j k scale modulus d, centred_point_mem j k scale modulus d, rfl, ?_⟩
  simp [distanceSq, centredPoint]

/-- If the radius covers the squared arguments then a complete enumeration contains a
point carrying the desired logarithm. -/
theorem exponent_occurs_in_enumeration {n : ℕ} (j k : Fin n → ℤ)
    (scale modulus : ℕ) (d radiusSq : ℤ) (candidates : Finset (Point n))
    (hradius : (∑ i, argument j k scale modulus d i ^ 2) + d ^ 2 ≤ radiusSq)
    (hcomplete : ∀ p ∈ sampleLattice j modulus,
      distanceSq (centre k scale modulus) p ≤ radiusSq → p ∈ candidates) :
    ∃ p ∈ candidates, p.2 = d := by
  obtain ⟨p, hp, hd, hdist⟩ := exists_lattice_point_at_distance j k scale modulus d
  refine ⟨p, hcomplete p hp ?_, hd⟩
  rw [hdist]
  exact hradius

/-- Each sample coordinate of a point in the radius-`R` ball is within `R` of the
centre in that coordinate. -/
theorem coordinate_abs_le_radius {n : ℕ} (v : Fin n → ℤ) (p : Point n)
    (R : ℤ) (hR : 0 ≤ R) (hp : distanceSq v p ≤ R ^ 2) (i : Fin n) :
    |p.1 i - v i| ≤ R := by
  have hi : (p.1 i - v i) ^ 2 ≤ ∑ a, (p.1 a - v a) ^ 2 :=
    Finset.single_le_sum (fun a _ => sq_nonneg (p.1 a - v a)) (Finset.mem_univ i)
  have hsum : (∑ i, (p.1 i - v i) ^ 2) ≤ R ^ 2 := by
    unfold distanceSq at hp
    linarith only [hp, sq_nonneg p.2]
  apply le_of_sq_le_sq _ hR
  simpa only [sq_abs] using hi.trans hsum

/-- For a radius strictly less than half the modulus, points with the same last
coordinate are equal. Any difference of sample coordinates is a modulus multiple. -/
theorem point_eq_of_last_eq {n : ℕ} (j v : Fin n → ℤ) (modulus : ℕ)
    (R : ℤ) (hR : 0 ≤ R) (hwidth : 2 * R < (modulus : ℤ)) {p q : Point n}
    (hp : p ∈ sampleLattice j modulus) (hq : q ∈ sampleLattice j modulus)
    (hpR : distanceSq v p ≤ R ^ 2) (hqR : distanceSq v q ≤ R ^ 2)
    (hlast : p.2 = q.2) : p = q := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  apply Prod.ext
  · funext i
    have ha := abs_le.mp (coordinate_abs_le_radius v (latticeMap j modulus a) R hR hpR i)
    have hb := abs_le.mp (coordinate_abs_le_radius v (latticeMap j modulus b) R hR hqR i)
    have hdiff : (latticeMap j modulus a).1 i - (latticeMap j modulus b).1 i =
        (modulus : ℤ) * (a.1 i - b.1 i) := by
      change a.2 = b.2 at hlast
      change a.2 * j i + (modulus : ℤ) * a.1 i - (b.2 * j i + modulus * b.1 i) = _
      rw [hlast]
      ring
    have hsmall : |(modulus : ℤ) * (a.1 i - b.1 i)| < modulus := by
      rw [← hdiff]
      exact lt_of_le_of_lt (abs_le.mpr ⟨by omega, by omega⟩ : _ ≤ 2 * R) hwidth
    have heq : a.1 i - b.1 i = 0 := by
      by_contra hne
      have hone : 1 ≤ |a.1 i - b.1 i| := by
        have hpos := abs_pos.mpr hne
        omega
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg modulus)] at hsmall
      have hlarge := mul_le_mul_of_nonneg_left hone (Int.natCast_nonneg modulus)
      rw [mul_one] at hlarge
      exact (not_lt_of_ge hlarge) hsmall
    rw [heq, mul_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  · exact hlast

/-- In the narrow-radius regime there are no more candidate lattice points than
allowed integer values of the short logarithm. -/
theorem candidate_count_le {n : ℕ} (j v : Fin n → ℤ) (modulus limit : ℕ)
    (R : ℤ) (hR : 0 ≤ R) (hwidth : 2 * R < (modulus : ℤ)) (candidates : Finset (Point n))
    (hpoints : ∀ p ∈ candidates, p ∈ sampleLattice j modulus ∧
      distanceSq v p ≤ R ^ 2 ∧ p.2 ∈ Finset.Ico (0 : ℤ) limit) :
    candidates.card ≤ limit := by
  classical
  have hinj : Set.InjOn (Prod.snd : Point n → ℤ) candidates := by
    intro p hp q hq hlast
    obtain ⟨hpL, hpR, _⟩ := hpoints p hp
    obtain ⟨hqL, hqR, _⟩ := hpoints q hq
    exact point_eq_of_last_eq j v modulus R hR hwidth hpL hqL hpR hqR hlast
  rw [← Finset.card_image_of_injOn hinj]
  have hsub : candidates.image Prod.snd ⊆ Finset.Ico (0 : ℤ) limit := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    exact (hpoints p hp).2.2
  simpa [Int.card_Ico] using Finset.card_le_card hsub

/-- In the group-order interval, verification against the group element identifies a
unique exponent even if the region contains other lattice points. -/
theorem verified_exponent_eq {G : Type*} [Group G] (g : G) {a b : ℤ}
    (ha : 0 ≤ a) (har : a < (orderOf g : ℤ)) (hb : 0 ≤ b) (hbr : b < (orderOf g : ℤ))
    (hverify : g ^ a = g ^ b) : a = b := by
  have hm := zpow_eq_zpow_iff_modEq.mp hverify
  change a % (orderOf g : ℤ) = b % (orderOf g : ℤ) at hm
  simpa only [Int.emod_eq_of_lt ha har, Int.emod_eq_of_lt hb hbr] using hm

/-- Appendix A.2.1 uses twice the sample modulus as a sufficient group-order
threshold for the no-wrap condition of the probability calculation. -/
theorem no_wrap_of_order_bound (m ell d order : ℕ)
    (hd : d < 2 ^ m) (horder : 2 ^ (m + ell + 1) ≤ order) :
    2 ^ (m + ell) + (2 ^ ell - 1) * d ≤ order := by
  calc
    _ ≤ 2 ^ (m + ell) + 2 ^ ell * 2 ^ m :=
      Nat.add_le_add_left (Nat.mul_le_mul (Nat.sub_le _ _) hd.le) _
    _ = 2 ^ (m + ell + 1) := by
      rw [pow_succ, ← pow_add, Nat.add_comm ell m, mul_two]
    _ ≤ order := horder

/-- A balanced remainder is within the radius exactly when some congruent
representative is within it. The nearest choice uses the floor or its successor. -/
theorem balanced_residue_fits_iff {modulus : ℕ} (hM : 0 < modulus) (value radius : ℤ) :
    |value.bmod modulus| ≤ radius ↔
      ∃ q : ℤ, |value - (modulus : ℤ) * q| ≤ radius := by
  constructor
  · intro h
    exact ⟨value.bdiv modulus, by rwa [← Int.bmod_eq_self_sub_mul_bdiv]⟩
  · rintro ⟨q, hq⟩
    let M : ℤ := modulus
    let r := value % M
    have hM' : 0 < M := Int.natCast_pos.mpr hM
    have hr₀ : 0 ≤ r := Int.emod_nonneg _ hM'.ne'
    have hrM : r < M := Int.emod_lt_of_pos _ hM'
    have heq : M * (value / M) + r = value := Int.mul_ediv_add_emod _ _
    have hnear : |value.bmod modulus| ≤ r ∧ |value.bmod modulus| ≤ M - r := by
      by_cases h : r < ((modulus : ℤ) + 1) / 2
      · rw [Int.bmod_eq_emod_of_lt h, abs_of_nonneg hr₀]
        exact ⟨le_rfl, by omega⟩
      · rw [Int.bmod_neg _ _ (le_of_not_gt h), abs_of_nonpos (sub_nonpos.mpr hrM.le)]
        exact ⟨by omega, by omega⟩
    by_cases hq' : q ≤ value / M
    · have hmul := mul_le_mul_of_nonneg_left hq' hM'.le
      exact hnear.1.trans (by linarith [(abs_le.mp hq).2])
    · have hmul := mul_le_mul_of_nonneg_left (show value / M + 1 ≤ q by omega) hM'.le
      rw [mul_add, mul_one] at hmul
      exact hnear.2.trans (by linarith [(abs_le.mp hq).1])

/-- Scan the short exponent interval with one balanced remainder test per row. -/
def boxCandidates {n : ℕ} (j k : Fin n → ℤ) (scale modulus limit : ℕ) (radius : ℤ) :
    Finset (Fin limit) :=
  Finset.univ.filter fun d => ∀ i, |argument j k scale modulus d.val i| ≤ radius

/-- The scan keeps exactly the exponents with a sample-lattice point in the
coordinatewise box centred at the paper's target. The last coordinate is fixed
to the exponent, as in Section 6. -/
theorem mem_box_candidates_iff {n : ℕ} (j k : Fin n → ℤ) (scale modulus limit : ℕ)
    (hM : 0 < modulus) (radius : ℤ) (d : Fin limit) :
    d ∈ boxCandidates j k scale modulus limit radius ↔
      ∃ p ∈ sampleLattice j modulus, p.2 = d.val ∧
        ∀ i, |p.1 i - centre k scale modulus i| ≤ radius := by
  simp only [boxCandidates, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨centredPoint j k scale modulus d.val, centred_point_mem j k scale modulus d.val,
      rfl, fun i => ?_⟩
    simpa [centredPoint] using h i
  · rintro ⟨_, ⟨a, rfl⟩, hd, hbox⟩ i
    change a.2 = (d.val : ℤ) at hd
    apply (balanced_residue_fits_iff hM _ _).2
    refine ⟨-(a.1 i + (-(scale : ℤ) * k i).bdiv modulus), ?_⟩
    have he : (d.val : ℤ) * j i + scale * k i -
        (modulus : ℤ) * (-(a.1 i + (-(scale : ℤ) * k i).bdiv modulus)) =
        (latticeMap j modulus a).1 i - centre k scale modulus i := by
      change (d.val : ℤ) * j i + scale * k i -
        (modulus : ℤ) * (-(a.1 i + (-(scale : ℤ) * k i).bdiv modulus)) =
        a.2 * j i + modulus * a.1 i - centre k scale modulus i
      rw [hd, centre, Int.bmod_eq_self_sub_mul_bdiv]
      ring
    rw [he]
    exact hbox i

/-- Fitting the same row bounds the balanced residue of the exponent difference
by twice the fitting radius. -/
theorem box_difference_error_le {modulus : ℕ} (hM : 0 < modulus)
    (j offset a b radius : ℤ) (ha : |(a * j + offset).bmod modulus| ≤ radius)
    (hb : |(b * j + offset).bmod modulus| ≤ radius) :
    |((a - b) * j).bmod modulus| ≤ 2 * radius := by
  obtain ⟨u, hu⟩ := (balanced_residue_fits_iff hM _ _).1 ha
  obtain ⟨v, hv⟩ := (balanced_residue_fits_iff hM _ _).1 hb
  apply (balanced_residue_fits_iff hM _ _).2
  refine ⟨u - v, ?_⟩
  rw [show (a - b) * j - (modulus : ℤ) * (u - v) =
    (a * j + offset - modulus * u) - (b * j + offset - modulus * v) by ring]
  exact (abs_sub _ _).trans (by linarith [add_le_add hu hv])

/-- A feasible exponent is the only result of the scan when every pair of
distinct short exponents is separated by some row at twice the box radius. -/
theorem box_candidates_eq_singleton {n : ℕ} (j k : Fin n → ℤ) (scale modulus limit : ℕ)
    (hM : 0 < modulus) (radius : ℤ) (d : Fin limit)
    (hd : d ∈ boxCandidates j k scale modulus limit radius)
    (hsep : ∀ a b : Fin limit, a ≠ b → ∃ i,
      2 * radius < |(((a.val : ℤ) - b.val) * j i).bmod modulus|) :
    boxCandidates j k scale modulus limit radius = {d} := by
  ext a
  rw [Finset.mem_singleton]
  constructor
  · intro ha
    by_contra hne
    obtain ⟨i, hi⟩ := hsep a d hne
    exact hi.not_ge (box_difference_error_le hM (j i) (scale * k i) _ _ radius
      ((Finset.mem_filter.mp ha).2 i) ((Finset.mem_filter.mp hd).2 i))
  · rintro rfl
    exact hd

/-- A source-width sample with nonzero second index recovers one short exponent
by the executable box test. -/
theorem box_candidates_source_width_example :
    boxCandidates (n := 1) (fun _ => 2) (fun _ => 1) (2 ^ 2) (2 ^ (2 + 1)) (2 ^ 2) 0 =
      {2} := by
  decide +kernel

/-- The two geometric tails, the zero bucket, and the omitted half-modulus
endpoint exhaust the adverse mass in the corrected Corollary 1 calculation. -/
theorem corrected_good_bucket_mass (Δ m κ : ℤ) (good lower upper zero endpoint : ℝ)
    (htotal : good + lower + upper + zero + endpoint = 1)
    (hlower : lower ≤ 2 ^ (1 - Δ)) (hupper : upper ≤ 2 ^ (1 - Δ))
    (hzero : zero ≤ 2 ^ (1 - m + κ)) (hend : endpoint ≤ 2 ^ (1 - m + κ)) :
    1 - 2 ^ (2 - Δ) - 2 ^ (2 - m + κ) ≤ good := by
  have hd : (2 : ℝ) ^ (2 - Δ) = 2 * 2 ^ (1 - Δ) := by
    rw [show 2 - Δ = 1 + (1 - Δ) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have hm : (2 : ℝ) ^ (2 - m + κ) = 2 * 2 ^ (1 - m + κ) := by
    rw [show 2 - m + κ = 1 + (1 - m + κ) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  rw [hd, hm]
  linarith

end Qatlib.Papers.ShortLogPost20
