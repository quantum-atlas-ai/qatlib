/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamLCUSim12.MultiproductFormula
public import Qatlib.Papers.HamLCUSim12.TaylorBounds.ShiftedMoments

@[expose] public section

/-!
# Suzuki approximation with shifted multiproduct weights

Apply the corrected moment rows to the actual recursive Suzuki words, with step
counts `1, …, k, N` and `k < N`. At recursion level `s` the single-step formula has
order `2(s+1)`. The corrected sum has error of order `2(s+1+k)+1` at zero from the
right. Its absolute coefficient mass is bounded by that of the original weights.

For the diagonal choice k = s+1, the generator mass is bounded by
`k (5/3)^s` times the input mass. Together with the factorial in the Taylor
remainder this gives `shiftedSuzuki_bound`. The rounded specialization uses
`integerNode η k = ⌈exp((k+1) γ_req)⌉` and `1 ≤ k ≤ 91`. This choice rounds the
terminal node directly. The exponent in Lemma 12 is rounded using k instead.

The bounds concern a corrected combination of operators. They leave the implementation
by postselection, the retry process and the full cost of simulation as separate questions.

## References

* [Childs and Wiebe, 2012][ChildsWiebe2012], arXiv:1202.5822v1, Lemmas 4 and 8.
* [Suzuki, 1990][Suzuki1990]
-/

open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open Qatlib.Papers.HamLCUSim12.Multiproduct
open Qatlib.Papers.HamLCUSim12.TaylorBounds
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace Qatlib.Papers.HamLCUSim12.MultiproductFormula

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The step counts of Definition 1 with an integer terminal node. -/
def multiproductSteps (k N : ℕ) (q : Fin (k + 1)) : ℕ :=
  if q.val < k then q.val + 1 else N

private theorem nodeFacts (k N : ℕ) (hN : k < N) :
    0 < (N : ℝ) ∧ NodesDistinct k N ∧
    (∀ q, 0 < multiproductSteps k N q) ∧
    ∀ q, (multiproductSteps k N q : ℝ) = mNode k N q := by
  refine ⟨by exact_mod_cast (show 0 < N by omega), ?_, ?_, ?_⟩
  · intro q hq
    exact_mod_cast (show N ≠ q.val + 1 by omega)
  · intro q
    unfold multiproductSteps
    split <;> omega
  · intro q
    by_cases hq : q.val < k <;> simp [multiproductSteps, mNode, hq]

/-- The corrected linear combination of actual Suzuki node words, using the
weights for `χ = s + 1`. Each node uses a positive number of steps when `k < N`. -/
def shiftedSuzuki (hs : List (Matrix I I ℂ)) (s k N : ℕ) (t : ℝ) : Matrix I I ℂ :=
  ∑ q, shiftedCoeff k (s + 1) N q • suzukiNode hs s (multiproductSteps k N q) t

/-- The explicit remainder for the corrected linear combination. Only positivity
and separation of the integer nodes are needed for the moment identities. -/
theorem shiftedSuzuki_tail (hs : List (Matrix I I ℂ)) (s k N : ℕ) (hN : k < N)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖shiftedSuzuki hs s k N t - NormedSpace.exp (t • hs.sum)‖ ≤
      (∑ q, |mCoeff k N q|) * subdivisionTail (recursiveSuzukiGenerators hs s) hs.sum (s + 1) k t := by
  obtain ⟨hp, hd, hr, he⟩ := nodeFacts k N hN
  obtain ⟨h₀, hrow⟩ := momentCondition_shiftedCoeff k (s + 1) N hp hd (by omega)
  have hpos : 0 ≤ subdivisionTail (recursiveSuzukiGenerators hs s) hs.sum (s + 1) k t := by
    rw [subdivisionTail_eq_scale]
    exact mul_nonneg (subdivisionTailScale_nonneg ..) (by positivity)
  refine (suzuki_multiproduct_full_defect_order hs s k _ _ hr h₀ ?_ t ht).trans
    (mul_le_mul_of_nonneg_right (shiftedCoeff_mass_le k (s + 1) N hp hd) hpos)
  simpa only [he] using hrow

private theorem scale_bound (gs : List (Matrix I I ℂ)) (H : Matrix I I ℂ)
    (χ k : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    subdivisionTailScale gs H χ k t ≤ subdivisionTailScale gs H χ k 1 := by
  have hb (x : ℝ) (hx : 0 ≤ x) :
      Real.exp (|t| * x) * x ^ (2 * (χ + k) + 1) / ((2 * (χ + k) + 1).factorial : ℝ) ≤
      Real.exp (|1| * x) * x ^ (2 * (χ + k) + 1) / ((2 * (χ + k) + 1).factorial : ℝ) := by
    rw [abs_one]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hx)) (by positivity)) (by positivity)
  exact add_le_add (hb _ (general_trotter_mass_nonneg gs)) (hb _ (norm_nonneg H))

/-- The order in Lemma 4 for the corrected weights. The matrices may fail to commute.
The generator list, recursion level, number of rows and terminal node are fixed in
the limit as the nonnegative step size tends to zero. -/
theorem shiftedSuzuki_order (hs : List (Matrix I I ℂ)) (s k N : ℕ) (hN : k < N) :
    (fun t : ℝ => shiftedSuzuki hs s k N t - NormedSpace.exp (t • hs.sum))
      =O[𝓝[≥] (0 : ℝ)] (fun t : ℝ => t ^ (2 * (s + 1 + k) + 1)) := by
  refine Asymptotics.IsBigO.of_bound ((∑ q, |mCoeff k N q|) *
    subdivisionTailScale (recursiveSuzukiGenerators hs s) hs.sum (s + 1) k 1) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with t (ht : 0 ≤ t) (ht' : t < 1)
  have h := shiftedSuzuki_tail hs s k N hN t ht
  rw [subdivisionTail_eq_scale, ← mul_assoc] at h
  rw [norm_pow, Real.norm_eq_abs]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (scale_bound _ _ _ _ t (by rw [abs_of_nonneg ht]; exact ht'.le))
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (by positivity))

private theorem step_scale (s : ℕ) :
    (8 * recursiveSuzukiScale s - 1) * ((s : ℝ) + 1) ≤ 5 / 3 * ((s : ℝ) + 2) := by
  let c := (4 : ℝ) ^ (1 / (2 * s + 3 : ℝ))
  have hc : c ^ (2 * s + 3) = 4 := by
    unfold c
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    push_cast
    rw [one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have h0 : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hb := one_add_mul_le_pow (show -2 ≤ c - 1 by linarith) (2 * s + 3)
  rw [add_sub_cancel, hc] at hb
  push_cast at hb
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have hc2 : c ≤ 2 := by
    by_contra! h
    nlinarith
  have hden : 0 < 4 - c := by linarith
  change (8 * (4 - c)⁻¹ - 1) * _ ≤ _
  field_simp
  nlinarith

private theorem append_mass (xs ys : List (Matrix I I ℂ)) :
    suzukiMass (xs ++ ys) = suzukiMass xs + suzukiMass ys := by
  simp [suzukiMass]

private theorem scaled_mass (xs : List (Matrix I I ℂ)) (a : ℝ) :
    suzukiMass (xs.map (fun X => a • X)) = |a| * suzukiMass xs := by
  simp only [suzukiMass, List.map_map, Function.comp_def, norm_smul, Real.norm_eq_abs]
  exact List.sum_map_mul_left xs norm |a|

/-- A bound adapted to the small-time regime of Lemma 8. Bernoulli's inequality
bounds each mass multiplier by `(5/3)(s+2)/(s+1)`, so the additional factors
telescope to a single factor `s+1`. -/
theorem recursive_mass_bound (hs : List (Matrix I I ℂ)) (s : ℕ) :
    suzukiMass (recursiveSuzukiGenerators hs s) ≤
      ((s : ℝ) + 1) * (5 / 3 : ℝ) ^ s * suzukiMass hs := by
  induction s with
  | zero => simpa using (recursive_suzuki_length_and_mass I hs 0).2
  | succ s ih =>
    have hu := (recursiveSuzukiScale_bounds s).1
    have hp : 0 < recursiveSuzukiScale s := by linarith
    have hm : 1 - 4 * recursiveSuzukiScale s < 0 := by linarith
    have hx := general_trotter_mass_nonneg hs
    simp only [recursiveSuzukiGenerators, append_mass, scaled_mass, abs_of_pos hp, abs_of_neg hm]
    calc
      _ = (8 * recursiveSuzukiScale s - 1) *
          suzukiMass (recursiveSuzukiGenerators hs s) := by ring
      _ ≤ (8 * recursiveSuzukiScale s - 1) *
          (((s : ℝ) + 1) * (5 / 3 : ℝ) ^ s * suzukiMass hs) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      _ = ((8 * recursiveSuzukiScale s - 1) * ((s : ℝ) + 1)) *
          ((5 / 3 : ℝ) ^ s * suzukiMass hs) := by ring
      _ ≤ (5 / 3 * ((s : ℝ) + 2)) * ((5 / 3 : ℝ) ^ s * suzukiMass hs) :=
        mul_le_mul_of_nonneg_right (step_scale s) (by positivity)
      _ = _ := by push_cast; ring

private theorem norm_sum_le_mass (hs : List (Matrix I I ℂ)) : ‖hs.sum‖ ≤ suzukiMass hs := by
  induction hs with
  | nil => simp [suzukiMass]
  | cons x xs ih =>
    rw [List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem power_le_factorial (k : ℕ) :
    (k : ℝ) ^ (4 * k + 1) ≤ ((4 * k + 1).factorial : ℝ) := by
  let n := 4 * k + 1
  have hc : (k : ℝ) * Real.exp 1 ≤ (n : ℝ) := by
    dsimp only [n]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Real.exp_one_lt_d9]
  have h := Real.pow_div_factorial_le_exp n (Nat.cast_nonneg _) n
  rw [← Real.exp_one_pow, div_le_iff₀ (by positivity)] at h
  apply le_of_mul_le_mul_right _ (pow_pos (Real.exp_pos 1) n)
  rw [← mul_pow, mul_comm _ (Real.exp 1 ^ n)]
  exact (pow_le_pow_left₀ (by positivity) hc n).trans h

private theorem factor_le_pow_two (k : ℕ) (hk : 1 ≤ k) :
    8 * ((k : ℝ) + 1) ≤ (2 : ℝ) ^ (4 * k + 1) := by
  have h : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  calc
    _ ≤ 8 * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)
    _ = 2 ^ (3 + k) := by rw [pow_add]; norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

private theorem one_tail_le (k : ℕ) (u a : ℝ) (hu : 0 ≤ u) (ha : 0 ≤ a)
    (hbound : a ≤ k * u) (hsmall : k * u ≤ Real.log 2) :
    Real.exp a * a ^ (4 * k + 1) / ((4 * k + 1).factorial : ℝ) ≤
      2 * u ^ (4 * k + 1) := by
  have he : Real.exp a ≤ 2 := (Real.exp_le_exp.mpr
    (hbound.trans hsmall)).trans_eq (Real.exp_log (by norm_num))
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ 2 * (k * u) ^ (4 * k + 1) :=
      mul_le_mul he (pow_le_pow_left₀ ha hbound _) (by positivity) (by norm_num)
    _ = 2 * u ^ (4 * k + 1) * (k : ℝ) ^ (4 * k + 1) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (power_le_factorial k) (by positivity)

/-- A small-step bound of the form in Eq. (39) with the corrected coefficients.
It uses any input mass budget `A` and any separated terminal step count at which
the original weights satisfy the cap. Both the moment rows and the Taylor remainder
are derived for the actual Suzuki words. -/
theorem shiftedSuzuki_bound (hs : List (Matrix I I ℂ)) (s N : ℕ) (hN : s + 1 < N)
    (A t : ℝ) (hA : suzukiMass hs ≤ A) (ht : 0 ≤ t)
    (hsmall : ((s : ℝ) + 1) * ((5 / 3 : ℝ) ^ s * A * t) ≤ Real.log 2)
    (hcap : ∀ q, |mCoeff (s + 1) N q| ≤ 2) :
    ‖shiftedSuzuki hs s (s + 1) N t - NormedSpace.exp (t • hs.sum)‖ ≤
      (2 * (5 / 3 : ℝ) ^ s * A * t) ^ (4 * (s + 1) + 1) := by
  let k := s + 1
  let u := (5 / 3 : ℝ) ^ s * A * t
  have hak := (general_trotter_mass_nonneg hs).trans hA
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hlog : k * u ≤ Real.log 2 := by simpa [k, u] using hsmall
  have hsc : A ≤ ((s : ℝ) + 1) * (5 / 3 : ℝ) ^ s * A := by
    exact le_mul_of_one_le_left hak (one_le_mul_of_one_le_of_one_le (by simp)
      (one_le_pow₀ (by norm_num)))
  have htbd (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ ((s : ℝ) + 1) * (5 / 3 : ℝ) ^ s * A) :
      Real.exp (|t| * a) * (|t| * a) ^ (4 * k + 1) / ((4 * k + 1).factorial : ℝ) ≤
        2 * u ^ (4 * k + 1) := by
    rw [abs_of_nonneg ht]
    apply one_tail_le k u _ hu (mul_nonneg ht ha) _ hlog
    refine (mul_le_mul_of_nonneg_left ha' ht).trans_eq ?_
    dsimp [k, u]
    push_cast
    ring
  have htaylor : subdivisionTail (recursiveSuzukiGenerators hs s) hs.sum (s + 1) (s + 1) t ≤
      4 * u ^ (4 * k + 1) := by
    rw [subdivisionTail, show 2 * (s + 1 + (s + 1)) + 1 = 4 * k + 1 by dsimp [k]; omega]
    have hx := htbd _ (general_trotter_mass_nonneg (recursiveSuzukiGenerators hs s))
      ((recursive_mass_bound hs s).trans (mul_le_mul_of_nonneg_left hA (by positivity)))
    have hy := htbd _ (norm_nonneg hs.sum) ((norm_sum_le_mass hs).trans (hA.trans hsc))
    exact (add_le_add hx hy).trans_eq (by ring)
  have hcoeff : ∑ q, |mCoeff (s + 1) N q| ≤ 2 * ((k : ℝ) + 1) := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun q _ => hcap q)).trans_eq ?_
    simp [k, mul_comm]
  refine (shiftedSuzuki_tail hs s (s + 1) N hN t ht).trans ?_
  calc
    _ ≤ (2 * ((k : ℝ) + 1)) * (4 * u ^ (4 * k + 1)) :=
      (mul_le_mul_of_nonneg_left htaylor (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hcoeff (by positivity))
    _ = 8 * ((k : ℝ) + 1) * u ^ (4 * k + 1) := by ring
    _ ≤ 2 ^ (4 * k + 1) * u ^ (4 * k + 1) :=
      mul_le_mul_of_nonneg_right (factor_le_pow_two k (by dsimp [k]; omega)) (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; dsimp [u]; ring

private theorem scaled_norm_mass (hs : List (Matrix I I ℂ)) {h : ℝ}
    (hh : ∀ X ∈ hs, ‖X‖ ≤ h) : suzukiMass hs ≤ hs.length * h := by
  induction hs with
  | nil => simp [suzukiMass]
  | cons X xs ih =>
    have h₀ := hh X (List.mem_cons_self ..)
    have h₁ := ih (fun Y hy => hh Y (List.mem_cons_of_mem _ hy))
    simp only [suzukiMass, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (add_le_add h₀ h₁).trans_eq (by ring)

/-- A concrete choice of the terminal node. For `k = s+1 ≤ 91` and the indicated η
window, the existing rounded-node estimate supplies the coefficient cap and node
separation. Each of the `m = hs.length` generators has operator norm at most `h`.
This gives the error in Eq. (39) at the stated small-time scale for the rescaled
weights. This is a single-step estimate for the corrected formula. -/
theorem shiftedSuzuki_rounded_bound (hs : List (Matrix I I ℂ)) (s : ℕ) (hs91 : s + 1 ≤ 91)
    (η h t : ℝ) (hlo : 305 / 1000 < η) (hhi : η < 312 / 1000)
    (hh : ∀ X ∈ hs, ‖X‖ ≤ h) (ht : 0 ≤ t)
    (hsmall : 4 * hs.length * ((s : ℝ) + 1) * (5 / 3 : ℝ) ^ s * h * t ≤ 3 * Real.log 2) :
    ‖shiftedSuzuki hs s (s + 1) (integerNode η (s + 1)).toNat t -
        NormedSpace.exp (t • hs.sum)‖ ≤
      (2 * hs.length * (5 / 3 : ℝ) ^ s * h * t) ^ (4 * (s + 1) + 1) := by
  let k := s + 1
  let N := (integerNode η k).toNat
  have hk : 1 ≤ k := Nat.succ_pos _
  have hcast : (N : ℝ) = ((integerNode η k : ℤ) : ℝ) := by
    obtain ⟨_, hn, he⟩ := integerNode_rounding_bridge η k
    exact hn.trans he
  have hN : k < N := by
    have hx := (correctedGamma_node_facts η hlo hhi k hk).2.2
    rw [← hcast] at hx
    have hp : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have he : (k : ℝ) < N := by
      by_contra! hle
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    exact_mod_cast he
  have hw : ∀ q, |mCoeff k N q| ≤ 2 := by
    rw [hcast]
    exact mCoeff_abs_le_two_of_lemma12 k hk η hlo hhi hs91
  have ht' : ((s : ℝ) + 1) * ((5 / 3 : ℝ) ^ s * (hs.length * h) * t) ≤ Real.log 2 := by
    linarith only [hsmall, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  refine (shiftedSuzuki_bound hs s N hN _ t (scaled_norm_mass hs hh) ht ht' hw).trans_eq ?_
  congr 1
  ring

end Qatlib.Papers.HamLCUSim12.MultiproductFormula
