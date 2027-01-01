/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.SpikeForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From the orthogonal estimate to a trial bound for the true gap

A linear combination of the two lowest eigenvectors eliminates
one projection. This gives an ordered-energy estimate before
applying the trial principle at the ground level.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike

open Coherent Matrix Set Tunneling
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- A lower energy bound on one orthogonal complement bounds the
second ordered eigenvalue. This includes possible multiplicity. -/
theorem second_level (ha : A.IsHermitian) (hc : 2 ≤ Fintype.card ι)
    (v : ι → ℝ) (E : ℝ)
    (hl : ∀ z : ι → ℝ, v ⬝ᵥ z = 0 → E*(∑ i, (z i)^2) ≤ mean z A)
    {u : ι → ℝ} (hu : Ground A u) : E ≤ mean u A + lowTwoGapD A ha := by
  obtain ⟨x,y,hx,hy,ho,he,hf⟩ := ground_pair ha hc
  have htop := lowTwoGapD_nonneg A ha
  have hmin := hx.2 u hu.1
  let a := v ⬝ᵥ x
  let b := v ⬝ᵥ y
  by_cases hz : a = 0
  · have h := hl x hz
    rw [hx.1,mul_one] at h
    linarith
  let z := a • y-b • x
  have hw : v ⬝ᵥ z = 0 := by
    rw [show z = a • y-b • x from rfl,dotProduct_sub,dotProduct_smul,dotProduct_smul]
    change a*b-b*a=0
    ring
  have hx' : x ⬝ᵥ x = 1 := by simpa only [dotProduct,← sq] using hx.1
  have hy' : y ⬝ᵥ y = 1 := by simpa only [dotProduct,← sq] using hy
  have ho' : y ⬝ᵥ x = 0 := by rw [dotProduct_comm,ho]
  have hn : ∑ i, (z i)^2 = a^2+b^2 := by
    rw [show ∑ i, (z i)^2 = z ⬝ᵥ z by simp only [dotProduct,sq]]
    simp only [z,sub_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_smul,
      hx',hy',ho,ho',smul_eq_mul]
    ring
  have hm : mean z A = a^2*(mean x A + lowTwoGapD A ha)+b^2*mean x A := by
    change z ⬝ᵥ (A *ᵥ z) = _
    simp only [z,mulVec_sub,mulVec_smul,hf,he,sub_dotProduct,smul_dotProduct,
      dotProduct_sub,dotProduct_smul,hx',hy',ho,ho',smul_eq_mul]
    ring
  have h := hl z hw
  rw [hn,hm] at h
  have hp : 0 < a^2+b^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hz) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  linarith only [h,mul_le_mul_of_nonneg_right hmin hp.le,mul_nonneg (sq_nonneg b) htop]

variable {n : ℕ} {d s : ℝ}

/-- The second level of the true spike is at least the first
excitation of the linear comparison, for every interior parameter. -/
theorem spike_second (hn : 0 < n) (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1)
    {u : Fin (n+1) → ℝ} (hu : Ground (spikeField n d s) u) :
    offset n d s + scale d s ≤ mean u (spikeField n d s) + spikeFieldGap n d s :=
  second_level (spikeField_isHermitian n d s) (by rw [Fintype.card_fin]; omega)
    _ _ (perpendicular hd hs) hu

/-- Every trial yields a lower bound on the gap after multiplication
by its squared norm. Normalization of the trial is unnecessary. -/
theorem trial_bound (hn : 0 < n) (hd : 0 < d) (hs : s ∈ Ico (0:ℝ) 1)
    (f : ℕ → ℝ) :
    scale d s*(average n (bias d s) (fun w => f w^2)-form n (bias d s) f) -
      wall n s (n/4)*mass n (bias d s) (n/4)*f (n/4)^2 ≤
      spikeFieldGap n d s * average n (bias d s) (fun w => f w^2) := by
  have ha := spikeField_isHermitian n d s
  obtain ⟨u,hu,_⟩ := separated ha (by rw [Fintype.card_fin]; omega)
  let v := dress n (bias d s) f
  have he := ground_lower ha hu v
  have hh := mul_le_mul_of_nonneg_right (spike_second hn hd hs hu)
    (Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (v i)))
  unfold v at he hh
  rw [norm (interior hd hs),energy hd hs] at he
  rw [norm (interior hd hs)] at hh
  linarith only [he,hh]

end Qatlib.Papers.AdiabVsAnn02.MainResults.QuantumSpike
