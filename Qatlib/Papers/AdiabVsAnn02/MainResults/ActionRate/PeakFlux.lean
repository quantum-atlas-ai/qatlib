/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.OneSide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bound on the squared product of amplitudes against physical flux
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate

open Real Coherent Tunneling Matrix Finset Triple
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}

/-- A pair of interior peaks separated by any cut is charged only one
action in units of the physical flux. -/
theorem peak_flux (hw : Wells q t θ φ) (hq : 3 ≤ q) (hU : (U : Filter ℕ) ≤ atTop)
    (hs : Tendsto S U (𝓝 s)) (ht : s ∈ Set.Ico (0:ℝ) 1)
    (hm : ∀ᶠ n in U, Mode q n (S n) (X n))
    (hi : ∀ᶠ n in U, Peak n (X n) (I n)) (hj : ∀ᶠ n in U, Peak n (X n) (J n))
    (hij : ∀ᶠ n in U, I n ≤ P n ∧ P n < J n) (hε : instantonAction q t θ φ < ε) :
    ∀ᶠ n in U, (X n (I n)*X n (J n))^2 ≤ exp (n*ε)*flux n (S n) (X n) (P n) := by
  obtain ⟨c,hc,hf⟩ := field_limit hs ht.2 hm
  let r := instantonAction q t θ φ
  have hd : 0 < (ε-r)/2 := half_pos (sub_pos.mpr hε)
  have he := peak_product hw hq hU hs ht hm hi hj
    (hij.mono fun _ h => h.1.trans h.2.le) hd
  have hh := absorb hU tendsto_const_nhds (show r+(ε-r)/2 < ε by linarith only [hd]) c⁻¹ 0
  filter_upwards [hm,hi,hj,hij,hf,he,hh] with n h hi' hj' hk hv h₁ h₂
  have hg := hk.2.trans_le hj'.1
  have hx : X n (I n)*X n (J n) ≤ 1 :=
    (mul_le_of_le_one_right (h.pos hi'.1).le (h.unit hj'.1)).trans (h.unit hi'.1)
  have hy := mul_le_of_le_one_right (mul_pos (h.pos hi'.1) (h.pos hj'.1)).le hx
  rw [pow_zero,mul_one,inv_mul_le_iff₀ hc] at h₂
  rw [sq]
  apply hy.trans
  apply (h₁ _ hk.1 hk.2).trans
  rw [flux,← mul_assoc _ (hopping _ _ _)]
  apply mul_le_mul_of_nonneg_right _ (mul_pos (h.pos hg.le) (h.pos hg)).le
  rw [mul_comm (exp _)]
  exact h₂.trans (mul_le_mul_of_nonneg_right (hv _ hg) (exp_pos _).le)

/-- A pair can always be bounded by the square of either endpoint. -/
theorem Mode.product_le (h : Mode q n s x) (hi : i ≤ n) (hj : j ≤ n) :
    (x i*x j)^2 ≤ x i^2 ∧ (x i*x j)^2 ≤ x j^2 :=
  ⟨pow_le_pow_left₀ (mul_pos (h.pos hi) (h.pos hj)).le
    (mul_le_of_le_one_right (h.pos hi).le (h.unit hj)) 2,
    pow_le_pow_left₀ (mul_pos (h.pos hi) (h.pos hj)).le
    (mul_le_of_le_one_left (h.pos hj).le (h.unit hi)) 2⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate
