/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapDebt
public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lower bound at the true second ordered eigenvalue
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent QuantumSpike
open Finset Real Set Matrix
variable {n : ℕ} {s p D : ℝ}

private theorem accounting (hD : 0 < D) (hn : 300 ≤ n)
    {K V X Z a b : ℝ} (hv : 0 ≤ V) (hk : V ≤ K) (hx : X ≤ n*K+(n:ℝ)/2*V)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 3/2*a+b ≤ 9/10*D)
    (hz : -(a*n)*X - b*(n:ℝ)^2*V ≤ Z) :
    D/12*(n:ℝ)^2*V ≤ pairs n*D*K+Z := by
  have h₀ : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hc : 99/100*(n:ℝ)^2 ≤ pairs n := by
    unfold pairs
    linarith only [mul_le_mul_of_nonneg_right h₀ (Nat.cast_nonneg (α := ℝ) n)]
  have h₁ : 0 ≤ pairs n*D-a*(n:ℝ)^2 := by
    have h₂ : a ≤ 99/100*D := by linarith
    linarith only [mul_le_mul_of_nonneg_right hc hD.le,
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg (n:ℝ))]
  have h₂ : D/12*(n:ℝ)^2 ≤ pairs n*D-(3/2*a+b)*(n:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hc hD.le,
      mul_le_mul_of_nonneg_right hl (sq_nonneg (n:ℝ)),
      mul_nonneg hD.le (sq_nonneg (n:ℝ))]
  linarith only [hz,mul_le_mul_of_nonneg_right h₂ hv,mul_le_mul_of_nonneg_left hk h₁,
    mul_le_mul_of_nonneg_left hx (show 0 ≤ a*n by positivity)]

private theorem charge (h : Matched s p D) (hs : s ∈ Ico (0:ℝ) 1)
    (hr : 100000000 ≤ (n:ℝ)*D^2) (hn : 1 ≤ n) (v : Fin (n+1) → ℝ) :
    -(quadraticLoss s p D*n)*(∑ i, ((i.val:ℝ)-n*p)^2*(v i)^2) -
      constantLoss s p D*(n:ℝ)^2*(∑ i, (v i)^2) ≤
      ∑ i, s*(residual n p i.val + penalty n i.val)*(v i)^2 := by
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc,← sub_mul]
  exact mul_le_mul_of_nonneg_right (h.layer hs hr hn (by omega : i.val ≤ n)) (sq_nonneg _)

/-- Excitations perpendicular to the matched product state pay
a uniform energy above the coherent reference, without assuming
that the product state itself is a true eigenvector. -/
theorem Matched.orthogonal (h : Matched s p D) (hs : s ∈ Ico (0:ℝ) 1)
    (hr : 100000000 ≤ (n:ℝ)*D^2) (hn : 300 ≤ n) (v : Fin (n+1) → ℝ)
    (hv : base n p ⬝ᵥ v = 0) :
    (anchor n s p D + D/12*(n:ℝ)^2)*(∑ i, (v i)^2) ≤ mean v (well n s) := by
  have hD := h.positive hs.2
  have ha : 0 ≤ quadraticLoss s p D :=
    add_nonneg (mul_nonneg hs.1 (loss_nonneg p)) (by positivity)
  have hb : 0 ≤ constantLoss s p D :=
    add_nonneg (mul_nonneg hs.1 (excess_nonneg h.interior)) (by positivity)
  rw [h.energy (by omega),add_mul,add_assoc]
  exact add_le_add le_rfl (accounting hD hn (sum_nonneg fun _ _ => sq_nonneg _)
    (kinetic_bound h.interior v hv) (uncertainty h.interior v)
    ha hb (h.budget hs) (charge h hs hr (by omega) v))

/-- The same comparison applies to the true second energy
of the auxiliary matrix, with multiplicities retained. -/
theorem Matched.second (h : Matched s p D) (hs : s ∈ Ico (0:ℝ) 1)
    (hr : 100000000 ≤ (n:ℝ)*D^2) (hn : 300 ≤ n) {u : Fin (n+1) → ℝ}
    (hu : Tunneling.Ground (well n s) u) :
    anchor n s p D + D/12*(n:ℝ)^2 ≤
      mean u (well n s)+lowTwoGapD (well n s) (well_self n s) :=
  second_level (well_self n s) (by rw [Fintype.card_fin];omega)
    (base n p) _ (h.orthogonal hs hr hn) hu

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
