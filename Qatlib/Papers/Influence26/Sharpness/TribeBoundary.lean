/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.Sharpness.TribeCertificates
import Mathlib.Tactic

/-!
# The conditional boundary probabilities of the tribes fibers

[Turturean2026], §9.1, pp. 55–56. Flipping a specified coordinate pairs the two oriented
boundaries. For balanced tribes the probability seen from a uniformly chosen rejecting
input has the exact denominator 2^w−1.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.Sharpness
open scoped Classical BigOperators

private theorem flipTribe_twice {w m : ℕ} (t : Fin m) (j : Fin w) :
    Function.Involutive (toggleTribe t j) := by
  intro x
  funext i k
  by_cases ht : i=t <;> by_cases hj : k=j <;> simp [toggleTribe,toggleBlock,Function.update,ht,hj]

private theorem mass_sum_of_indicators {X : Type} [Fintype X] (P Q H : X → Prop)
    (hh : ∀ x, (if P x then (1:ℝ) else 0) + (if Q x then 1 else 0) = if H x then 1 else 0) :
    finiteMass P + finiteMass Q = finiteMass H := by
  unfold finiteMass
  rw [←add_div, ←Finset.sum_add_distrib]
  exact congrArg (fun t : ℝ => t/Fintype.card X) (Finset.sum_congr rfl (fun x _ => hh x))

/-- A fixed bit-flip pairs the two orientations of a tribes boundary edge equiprobably. -/
theorem oriented_tribes_boundary {w m : ℕ} (t : Fin m) (j : Fin w) :
    let a := finiteMass (fun x : TribeInput w m => HasTribe x ∧ ¬HasTribe (toggleTribe t j x))
    let b := finiteMass (fun x : TribeInput w m => ¬HasTribe x ∧ HasTribe (toggleTribe t j x))
    let u := finiteMass (fun x : TribeInput w m => ¬(HasTribe x ↔ HasTribe (toggleTribe t j x)))
    a = u/2 ∧ b = u/2 := by
  dsimp only
  let P := fun x : TribeInput w m => HasTribe x ∧ ¬HasTribe (toggleTribe t j x)
  let Q := fun x : TribeInput w m => ¬HasTribe x ∧ HasTribe (toggleTribe t j x)
  have he : finiteMass P = finiteMass Q := by
    let I (A : TribeInput w m → Prop) (x : TribeInput w m) : ℝ :=
      @ite ℝ (A x) (Classical.propDecidable _) 1 0
    have h (x : TribeInput w m) : I P (toggleTribe t j x) = I Q x := by
      by_cases hx : HasTribe x <;> by_cases hflip : HasTribe (toggleTribe t j x) <;>
        simp [I, P, Q, flipTribe_twice t j x, hx, hflip]
    have hs := Equiv.sum_comp (Function.Involutive.toPerm _ (flipTribe_twice t j)) (I P)
    change (∑ x, I P (toggleTribe t j x)) = ∑ x, I P x at hs
    simp_rw [h] at hs
    exact congrArg (fun z : ℝ => z / (Fintype.card (TribeInput w m) : ℝ)) hs.symm
  have hadd := mass_sum_of_indicators P Q (fun x => ¬(HasTribe x ↔ HasTribe (toggleTribe t j x)))
    (fun x => by by_cases ha : HasTribe x <;> by_cases hb : HasTribe (toggleTribe t j x) <;> simp [P,Q,ha,hb])
  change finiteMass P = _ ∧ finiteMass Q = _
  constructor <;> linarith

/-- The output fibers partition the full uniform cube. -/
private theorem mass_tribes_complement (w m : ℕ) :
    finiteMass (fun x : TribeInput w m => HasTribe x) +
    finiteMass (fun x : TribeInput w m => ¬HasTribe x) = 1 := by
  have h := mass_sum_of_indicators (fun x : TribeInput w m => HasTribe x) (fun x => ¬HasTribe x)
    (fun _ => True) (fun x => by by_cases h : HasTribe x <;> simp [h])
  simpa [finiteMass,TribeInput,TribeBlock] using h

/-- Conditional probability of leaving the zero fiber equals 1/(2^w−1). -/
theorem balanced_conditional_reject_flip {w : ℕ} (hw : 0<w) (t : Fin (2^w)) (j : Fin w) :
    finiteMass (fun x : TribeInput w (2^w) => ¬HasTribe x ∧ HasTribe (toggleTribe t j x)) /
      finiteMass (fun x : TribeInput w (2^w) => ¬HasTribe x) =
      1/((2:ℝ)^w-1) := by
  rw [(oriented_tribes_boundary t j).2, tribes_zero_probability,tribes_flip_probability]
  let r := 1-1/(2:ℝ)^w
  have hm : 1<(2:ℝ)^w := one_lt_pow₀ (by norm_num) (ne_of_gt hw)
  have h0 : 0 < r := by
    dsimp [r]
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    simpa using hm
  have hp : r^(2^w) = r^(2^w-1)*r := by
    have hn : 0<(2:ℕ)^w := by positivity
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^w by omega)]
    rw [pow_succ]
  change (2/(2:ℝ)^w*r^(2^w-1)/2)/r^(2^w) = _
  rw [hp]
  have he : r * ((2:ℝ)^w) = (2:ℝ)^w-1 := by dsimp [r]; field_simp
  field_simp [ne_of_gt h0,sub_ne_zero.mpr (ne_of_gt hm)]
  nlinarith [congrArg (fun z : ℝ => z*r^(2^w-1)) he]

/-- Bernoulli's inequality bounds the probability that m−1 ordinary balanced tribes all fail. -/
private theorem other_tribes_mass_le_half {m : ℕ} (hm : 1 < m) :
    (1 - 1/(m:ℝ))^(m-1) ≤ 1/2 := by
  have hmr : (1:ℝ) < m := by exact_mod_cast hm
  let r := 1 - 1/(m:ℝ)
  have h0 : 0<r := by dsimp [r]; rw [sub_pos,div_lt_iff₀ (by positivity)]; simpa using hmr
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/((m:ℝ)-1) by
    exact (by norm_num : (-2:ℝ) ≤ 0).trans
      (one_div_nonneg.mpr (sub_nonneg.mpr hmr.le))) (m-1)
  have hc : (↑(m-1 : ℕ):ℝ) = (m:ℝ)-1 := by
    rw [Nat.cast_sub (show 1 ≤ m from hm.le), Nat.cast_one]
  rw [hc] at h
  have he : 1+1/((m:ℝ)-1) = 1/r := by
    dsimp [r]
    have hmn : (m:ℝ)-1 ≠ 0 := by linarith
    have hnr : (m:ℝ) ≠ 0 := by linarith
    field_simp; ring
  have hb : (m:ℝ)-1 ≠ 0 := by linarith
  rw [he,div_pow,one_pow] at h
  have h' : (2:ℝ) ≤ 1/r^(m-1) := by simpa [hb, one_div, one_add_one_eq_two] using h
  have hh := (le_div_iff₀ (pow_pos h0 _)).mp h'
  change r^(m-1) ≤ 1/2
  linarith

/-- On the accepting fiber, the conditional probability of a fixed pivotal flip is ≤2⁻ʷ. -/
theorem balanced_conditional_accept_flip {w : ℕ} (hw : 0<w) (t : Fin (2^w)) (j : Fin w) :
    finiteMass (fun x : TribeInput w (2^w) => HasTribe x ∧ ¬HasTribe (toggleTribe t j x)) /
      finiteMass (fun x : TribeInput w (2^w) => HasTribe x) ≤ 1/(2:ℝ)^w := by
  rw [(oriented_tribes_boundary t j).1,tribes_flip_probability]
  let a := finiteMass (fun x : TribeInput w (2^w) => HasTribe x)
  let q := finiteMass (fun x : TribeInput w (2^w) => ¬HasTribe x)
  have hadd : a+q=1 := mass_tribes_complement w (2^w)
  have hq : q < 1/2 := (balanced_tribes_zero_range hw).2
  have ha : 0<a := by linarith
  have hn : 1 < (2:ℕ)^w := one_lt_pow₀ (by decide) (ne_of_gt hw)
  have hother : (1-1/(2:ℝ)^w)^(2^w-1) ≤ 1/2 := by
    simpa using other_tribes_mass_le_half hn
  change (2/(2:ℝ)^w * (1-1/(2:ℝ)^w)^(2^w-1)/2) / a ≤ _
  rw [div_le_iff₀ ha]
  have hcomp : (1-1/(2:ℝ)^w)^(2^w-1) ≤ a := by linarith
  convert mul_le_mul_of_nonneg_left hcomp (by positivity : 0 ≤ 1/(2:ℝ)^w) using 1; ring

end Qatlib.Papers.Influence26.Sharpness
