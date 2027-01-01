/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.TrapOrthogonal
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform quadratic gap for the auxiliary right well
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap

open Qatlib.Papers.AdiabVsAnn02.MainResults Coherent QuantumSpike
open Finset Real Set Filter
open scoped Topology
variable {n : ℕ} {s p D δ : ℝ}

/-- Sufficient size for all the auxiliary estimates. The endpoint
distance δ is fixed first, independently of n and the run time. -/
def Ready (n : ℕ) (δ : ℝ) : Prop :=
  10000 ≤ n ∧ 400000000 ≤ (n:ℝ)*δ^2 ∧ (n:ℝ)^3*(255/256:ℝ)^n ≤ 1

/-- Every fixed positive endpoint distance admits the required
finite-size margins eventually. -/
theorem eventually_ready (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, Ready n δ := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (show 0 < δ^2 by positivity)
  have hu := tendsto_pow_const_mul_const_pow_of_lt_one 3 (r := (255/256:ℝ))
    (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 10000,ht.eventually (eventually_ge_atTop 400000000),
    hu.eventually (ge_mem_nhds zero_lt_one)] with n hn hr hs
  exact ⟨hn,hr,hs⟩

/-- An expectation against squared coherent amplitudes is exactly
the corresponding binomial expectation. -/
theorem coherent (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) (f : ℕ → ℝ) :
    (∑ i, f i.val*(base n p i)^2) = average n p f := by
  rw [average,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [base,dress,mul_one,root_sq hp (by omega)]
  ring

/-- The product vector reaches the coherent reference energy up to
the exponentially small expected penalty. -/
theorem Matched.first (h : Matched s p D) (hs : s ∈ Ico (0:ℝ) 1)
    (hr : Ready n δ) {u : Fin (n+1) → ℝ} (hu : Tunneling.Ground (well n s) u) :
    mean u (well n s) ≤ anchor n s p D + 1 := by
  have hp := h.interior
  have hv : ∑ i, (base n p i)^2 = 1 := by
    rw [base,QuantumSpike.norm hp]
    simp [average,total]
  have hn : 0 < n := by have := hr.1;omega
  refine (hu.2 (base n p) hv).trans ?_
  rw [h.energy hn,hv,mul_one,kinetic_zero hp,mul_zero,add_zero]
  apply add_le_add le_rfl
  simp only [mul_assoc,← mul_sum,add_mul,sum_add_distrib]
  rw [coherent hp n (residual n p),coherent hp n (penalty n),residual_mean,zero_add]
  exact (mul_le_mul_of_nonneg_left ((penalty_mean h.1 n).trans hr.2.2) hs.1).trans
    (by simpa using hs.2.le)

/-- On every interval bounded away from the endpoint the actual
auxiliary gap is at least δ n²/32. The proof does not assume a
spectral gap for the original Hamiltonian across its crossing. -/
theorem well_gap (hδ : 0 < δ) (hn : Ready n δ) (hs : s ∈ Icc (0:ℝ) (1-δ)) :
    δ/32*(n:ℝ)^2 ≤ lowTwoGapD (well n s) (well_self n s) := by
  have h : s ∈ Ico (0:ℝ) 1 := ⟨hs.1,by linarith [hs.2]⟩
  obtain ⟨p,D,hm⟩ := matched h
  have hd : δ/2 ≤ D := by linarith [hm.scale h.2,hs.2]
  have hb : 100000000 ≤ (n:ℝ)*D^2 := by
    linarith only [hn.2.1,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hd 2) (Nat.cast_nonneg (α := ℝ) n)]
  have h₀ := hn.1
  obtain ⟨u,hu,_⟩ := Tunneling.separated (well_self n s) (by rw [Fintype.card_fin];omega)
  have he := hm.second h hb (by omega) hu
  have hf := hm.first h hn hu
  have hv : (10000:ℝ) ≤ n := by exact_mod_cast h₀
  linarith only [he,hf,mul_le_mul_of_nonneg_right hd (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_right (hm.large h hb) (Nat.cast_nonneg (α := ℝ) n),hv]

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Slow.Trap
