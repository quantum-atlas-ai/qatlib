/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TruncTaylor14.FactorialTaylor.WordSeries
public import Qatlib.Papers.TruncTaylor14.PrepareSelectTaylor

@[expose] public section

/-!
# The order register of a Taylor segment

In the preparation between Eqs. (22) and (23) of [BerryEtAl2015Taylor],
summing the weights of all terms at a fixed order introduces a power of
the coefficient mass. Thus the time parameter for the unary rotations
is the scaled duration of this segment. The result concerns the ordinary
Taylor words before the addition of cancelling terms.

## Main statements

* `prepared_order` identifies the Born probabilities of the unary circuit
  with the normalized order marginal of the actual words.
* `prepared_order_iff` characterizes the matching nonnegative parameters.
* `global_time_iff` determines when using the total time in place of the
  scaled duration gives the same distribution.
* `one_segment_order_zero` gives a one-segment example with a strict mismatch.

## References

* [Berry et al., 2015][BerryEtAl2015Taylor], p. 3, Eqs. (17)–(23).
-/

noncomputable section
open Qatlib.Papers.TruncTaylor14.PrepareSelectAmplitude
open Qatlib.Papers.TruncTaylor14.PrepareSelectCount
open Qatlib.Papers.TruncTaylor14.ResourceCount
open Qatlib.Papers.TruncTaylor14.PrepareSelectTaylor
open Qatlib.Papers.TruncTaylor14.FactorialTaylor.WordSeries
open Qatlib.Concepts.CoherentSim.TaylorEncoding

namespace Qatlib.Papers.TruncTaylor14.PrepareSelect

variable {J : Type} [Fintype J] {K : ℕ}

/-- The mass of all words at the measured order divided by the mass of
the complete unpadded prefix. Absolute values allow phases to be absorbed
into the selected operators. -/
def orderMarginal (h : J → ℝ) (τ : ℝ) (k : Fin (K + 1)) : ℝ :=
  (∑ a : Fin k.val → J, |wordWeight h τ ⟨k.val, a⟩|) /
    ∑ n ∈ Finset.range (K + 1), ∑ a : Fin n → J, |wordWeight h τ ⟨n, a⟩|

private theorem level (h : J → ℝ) (τ : ℝ) (n : ℕ) :
    ∑ a : Fin n → J, |wordWeight h τ ⟨n, a⟩| = taylorWeight (taylorLambda h * |τ|) n := by
  simp only [wordWeight, abs_mul, abs_div, abs_pow, Nat.abs_cast, Finset.abs_prod,
    ← Finset.mul_sum, taylor_sum_prod_abs, taylorWeight, mul_pow]
  ring

private theorem marginal_eq (h : J → ℝ) (τ : ℝ) (k : Fin (K + 1)) :
    orderMarginal h τ k =
      taylorWeight (taylorLambda h * |τ|) k.val / taylorMass (taylorLambda h * |τ|) K := by
  simp [orderMarginal, level, taylorMass, taylorTail]

private theorem weight_zero (n : ℕ) : taylorWeight 0 n = if n = 0 then 1 else 0 := by
  cases n <;> simp [taylorWeight]

private theorem mass_zero (K : ℕ) : taylorMass 0 K = 1 := by
  simp [taylorMass, taylorTail, weight_zero]

-- With zero first angle no amplitude enters the controlled successors.
private theorem idle (θ : ℕ → ℝ) (h : θ 0 = 0) (n k : ℕ) :
    cascadeAmplitude θ n k = if k = 0 then 1 else 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [cascadeAmplitude_one, h]
    | succ n =>
      rw [cascadeAmplitude, ih, ih]
      by_cases hk : k = 0 <;> simp [hk]

private theorem measured {u : ℝ} (hu : 0 ≤ u) (k : Fin (K + 1)) :
    ‖cascadePrepared K (fun i => taylorAngle u K i.val) (unaryReg K k)‖ ^ 2 =
      taylorWeight u k.val / taylorMass u K := by
  rcases hu.eq_or_lt with e | hp
  · subst u
    have hz : taylorAngle 0 K 0 = 0 := by
      rw [taylorAngle, taylorAmplitude, taylorTailNorm, ← taylorMass, mass_zero, weight_zero]
      simp
    rw [cascadePrepared_eq_unaryState_all, unaryState_entry, idle _ hz, weight_zero, mass_zero]
    split <;> norm_num
  · exact taylor_prepared_born hp K k

/-- The unary order register prepared with the scaled duration samples exactly
the order marginal of the segment. This also covers zero duration or zero mass. -/
theorem prepared_order (h : J → ℝ) (τ : ℝ) (k : Fin (K + 1)) :
    let u := taylorLambda h * |τ|
    ‖cascadePrepared K (fun i => taylorAngle u K i.val) (unaryReg K k)‖ ^ 2 =
      orderMarginal h τ k := by
  intro u
  have hu : 0 ≤ u := mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  exact (measured hu k).trans (marginal_eq h τ k).symm

private theorem mass_pos {u : ℝ} (hu : 0 ≤ u) (K : ℕ) : 0 < taylorMass u K := by
  rcases hu.eq_or_lt with e | hp
  · subst u
    rw [mass_zero]
    exact one_pos
  · exact taylorTail_pos hp (Nat.zero_le K)

/-- For a positive cutoff the unary order distribution determines the
nonnegative rotation parameter uniquely. At degree zero every input
prepares the empty word. -/
theorem prepared_order_iff (h : J → ℝ) (τ : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (∀ k : Fin (K + 1),
      ‖cascadePrepared K (fun i => taylorAngle u K i.val) (unaryReg K k)‖ ^ 2 =
        orderMarginal h τ k) ↔ K = 0 ∨ u = taylorLambda h * |τ| := by
  let v := taylorLambda h * |τ|
  have hv : 0 ≤ v := mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  constructor
  · intro eq
    by_cases hz : K = 0
    · exact Or.inl hz
    right
    have ratios (k : Fin (K + 1)) :
        taylorWeight u k.val / taylorMass u K = taylorWeight v k.val / taylorMass v K :=
      (measured hu k).symm.trans ((eq k).trans (marginal_eq h τ k))
    have same : taylorMass u K = taylorMass v K := by
      simpa [taylorWeight] using ratios ⟨0, by omega⟩
    apply (div_left_inj' (mass_pos hv K).ne').mp
    simpa [taylorWeight, same] using ratios ⟨1, by omega⟩
  · rintro (rfl | rfl) k
    · rw [measured hu, marginal_eq, show k.val = 0 by omega]
      simp [taylorWeight, taylorMass, taylorTail]
    · exact prepared_order h τ k

/-- If the physical duration is `t / r`, using the full time `t` in the
unary register gives the required distribution at positive cutoff exactly
when `t = 0` or the coefficient mass equals the segment count. -/
theorem global_time_iff (h : J → ℝ) {t : ℝ} (ht : 0 ≤ t) {r : ℕ} (hr : 0 < r)
    (hK : 1 ≤ K) :
    (∀ k : Fin (K + 1),
      ‖cascadePrepared K (fun i => taylorAngle t K i.val) (unaryReg K k)‖ ^ 2 =
        orderMarginal h (t / r) k) ↔ t = 0 ∨ taylorLambda h = r := by
  rw [prepared_order_iff h _ ht, or_iff_right (by omega : K ≠ 0),
    abs_of_nonneg (by positivity : 0 ≤ t / (r : ℝ)), ← mul_div_assoc,
    eq_div_iff (by positivity : (r : ℝ) ≠ 0), mul_comm (taylorLambda h), mul_eq_mul_left_iff]
  tauto

/-- A single coefficient of two and duration `(log 2) / 2` give one full
segment. For every positive cutoff, feeding the physical duration to the
rotations overweights order zero. Feeding `log 2` matches every order.
This distinguishes the two readings of the preparation parameter in
[BerryEtAl2015Taylor], p. 3. -/
theorem one_segment_order_zero (hK : 1 ≤ K) :
    let h := fun _ : Unit => (2 : ℝ)
    let t := Real.log 2 / 2
    ⌈taylorLambda h * t / Real.log 2⌉₊ = 1 ∧
    orderMarginal h t (0 : Fin (K + 1)) <
      ‖cascadePrepared K (fun i => taylorAngle t K i.val) (unaryReg K 0)‖ ^ 2 ∧
    ∀ k : Fin (K + 1),
      ‖cascadePrepared K (fun i => taylorAngle (Real.log 2) K i.val) (unaryReg K k)‖ ^ 2 =
        orderMarginal h t k := by
  intro h t
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 < t := half_pos hp
  have lt : t < Real.log 2 := half_lt_self hp
  have strength : taylorLambda h * t = Real.log 2 := by
    simp [taylorLambda, h, t]
    ring
  have scale : taylorLambda h * |t| = Real.log 2 := by rwa [abs_of_pos ht]
  refine ⟨by rw [strength, div_self hp.ne']; simp, ?_, ?_⟩
  · have mass : taylorMass t K < taylorMass (Real.log 2) K := by
      simp only [taylorMass, taylorTail, Nat.zero_le, ↓reduceIte, taylorWeight]
      apply Finset.sum_lt_sum
      · exact fun n _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.le lt.le n) (by positivity)
      · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using lt⟩
    rw [measured ht.le, marginal_eq, scale]
    simpa [taylorWeight] using one_div_lt_one_div_of_lt (mass_pos ht.le K) mass
  · intro k
    rw [← scale]
    exact prepared_order h t k

end Qatlib.Papers.TruncTaylor14.PrepareSelect
