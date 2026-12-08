/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseSourceResource

@[expose] public section

/-!
# Polynomial and logarithmic bounds for the complete phase readout

[Kitaev1995], Theorem 1. The fixed decoder ledger is bounded by a
degree-six polynomial, and the logarithm of the number of scales can
be absorbed into that polynomial without changing the error-dependent
linear-register coefficient.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The displayed fixed decoder ledger admits a uniform polynomial bound. -/
theorem phase_fixed_decoder_work_polynomial (n : ℕ) :
    phaseFixedDecoderWorkBound n ≤ 22170*(n+1)^6 := by
  let m := n+1
  let k := 2*n+2
  let f := 4*n+2
  let w := phaseRationalWordWidth n
  have hm : 0 < m := by dsimp only [m]; omega
  have hk : k ≤ 2*m := by dsimp only [k, m]; omega
  have hf : f ≤ 4*m := by dsimp only [f, m]; omega
  have hf' : f+1 ≤ 4*m := by dsimp only [f, m]; omega
  have hw : w ≤ 8*m^2 := by
    change k*(f+1) ≤ _
    calc
      _ ≤ (2*m)*(4*m) := Nat.mul_le_mul hk hf'
      _ = _ := by ring
  have hp (j : ℕ) (hj : j ≤ 6) : m^j ≤ m^6 := Nat.pow_le_pow_right hm hj
  have h0 : 1 ≤ m^6 := by simpa only [pow_zero] using hp 0 (by decide)
  have h1 : m ≤ m^6 := by simpa only [pow_one] using hp 1 (by decide)
  have h2 := hp 2 (by decide)
  have h3 := hp 3 (by decide)
  have h4 := hp 4 (by decide)
  have h5 := hp 5 (by decide)
  have hA : f*(14*k^2+18*k) ≤ 368*m^6 := by
    calc
      _ ≤ (4*m)*(14*(2*m)^2+18*(2*m)) := by gcongr
      _ = 224*m^3+144*m^2 := by ring
      _ ≤ _ := by omega
  have hB : (f+1)*f*(11*w^2+15*w) ≤ 13184*m^6 := by
    calc
      _ ≤ (4*m)*(4*m)*(11*(8*m^2)^2+15*(8*m^2)) := by gcongr
      _ = 11264*m^6+1920*m^4 := by ring
      _ ≤ _ := by omega
  have hC : 6*w*(f+1) ≤ 192*m^6 := by
    calc
      _ ≤ 6*(8*m^2)*(4*m) := by gcongr
      _ = 192*m^3 := by ring
      _ ≤ _ := by omega
  have hD : (f+1)*(22*w^2+81*w+15) ≤ 8284*m^6 := by
    calc
      _ ≤ (4*m)*(22*(8*m^2)^2+81*(8*m^2)+15) := by gcongr
      _ = 5632*m^5+2592*m^3+60*m := by ring
      _ ≤ _ := by omega
  have hE : 16*w+2+6*k ≤ 142*m^6 := by
    calc
      _ ≤ 16*(8*m^2)+2+6*(2*m) := by gcongr
      _ = 128*m^2+12*m+2 := by ring
      _ ≤ _ := by omega
  change f*(14*k^2+18*k)+(f+1)*f*(11*w^2+15*w)+6*w*(f+1)+
    (f+1)*(22*w^2+81*w+15)+16*w+2+6*k ≤ 22170*m^6
  omega

/-- The fixed ordinary-Q term, including the answer copy, is also
bounded by a degree-six polynomial. -/
theorem phase_source_fixed_gate_polynomial (n : ℕ) :
    phaseSourceFixedGateBound n ≤ 133193*(n+1)^6 := by
  let m := n+1
  have hm : 0 < m := by dsimp only [m]; omega
  have h1 : m ≤ m^6 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hm (show 1 ≤ 6 by decide)
  have h2 : m^2 ≤ m^6 := Nat.pow_le_pow_right hm (by decide)
  have h0 : 1 ≤ m^6 := (show 1 ≤ m from hm).trans h1
  have hn : n ≤ m := Nat.le_succ _
  have hw : phaseRationalWordWidth n ≤ 8*m^2 := by
    calc
      (2*n+2)*(4*n+2+1) ≤ (2*m)*(4*m) := by
        apply Nat.mul_le_mul <;> dsimp only [m] <;> omega
      _ = _ := by ring
  have hd := phase_fixed_decoder_work_polynomial n
  change phaseFixedDecoderWorkBound n ≤ 22170*m^6 at hd
  change 72*(2*n-2)+6*phaseFixedDecoderWorkBound n+13+2*phaseRationalWordWidth n ≤ 133193*m^6
  omega

/-- The total count of ordinary Q gates and oracle calls has a polynomial term independent of
accuracy plus a logarithmic term with a coefficient linear in the
permutation register size. -/
theorem phase_source_operation_growth_bound (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    let l := (2*n-2)+1
    let s := multiscalePhaseSamples l ε
    let C := 36/(Real.sin (Real.pi*(1/16)))^2
    ((5130*l*s+phaseSourceFixedGateBound n : ℕ) : ℝ) ≤
      (133193+10260*(1+8*C))*((n : ℝ)+1)^6+10260*C*n*Real.log (1/ε) := by
  let l := (2*n-2)+1
  let s := multiscalePhaseSamples l ε
  let C := 36/(Real.sin (Real.pi*(1/16)))^2
  let T := 1+C*Real.log (4*(l : ℝ)/ε)
  let L := Real.log (1/ε)
  let m := n+1
  have hl : 0 < l := by dsimp only [l]; omega
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hscale : (l : ℝ) ≤ 2*(n : ℝ) := by exact_mod_cast (show l ≤ 2*n by dsimp only [l]; omega)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hT : 0 ≤ T := by
    have h := multiscale_phase_samples_log_bound l hl ε hε hε1
    exact (Nat.cast_nonneg s : (0 : ℝ) ≤ s).trans h
  have hL : Real.log (4*(l : ℝ)/ε) ≤ 8*(n : ℝ)+L := by
    rw [show 4*(l : ℝ)/ε = (4*(l : ℝ))*(1/ε) by ring,
      Real.log_mul (by positivity) (by positivity)]
    have h := Real.log_le_sub_one_of_pos (show 0 < 4*(l : ℝ) by positivity)
    change _ ≤ 8*(n : ℝ)+Real.log (1/ε)
    linarith only [h, hscale]
  have hP : (phaseSourceFixedGateBound n : ℝ) ≤ 133193*((n : ℝ)+1)^6 := by
    exact_mod_cast phase_source_fixed_gate_polynomial n
  have hm : 0 < m := by dsimp only [m]; omega
  have hM (i : ℕ) (hi : i ≤ 6) : m^i ≤ m^6 := Nat.pow_le_pow_right hm hi
  have h₁ : (n : ℝ) ≤ ((n : ℝ)+1)^6 := by
    have h := (Nat.le_succ n).trans (show m ≤ m^6 by simpa only [pow_one] using hM 1 (by decide))
    exact_mod_cast h
  have h₂ : (n : ℝ)^2 ≤ ((n : ℝ)+1)^6 := by
    have h := (Nat.pow_le_pow_left (Nat.le_succ n) 2).trans (hM 2 (by decide))
    exact_mod_cast h
  have hlog : ((5130*l*s+phaseSourceFixedGateBound n : ℕ) : ℝ) ≤
      5130*(l : ℝ)*T+phaseSourceFixedGateBound n := by
    obtain ⟨hq, hg⟩ := phase_source_readout_log_bounds (n := n) ε hε hε1
    change ((2*l*s : ℕ) : ℝ) ≤ 2*(l : ℝ)*T at hq
    change ((5128*l*s+phaseSourceFixedGateBound n : ℕ) : ℝ) ≤
      5128*(l : ℝ)*T+phaseSourceFixedGateBound n at hg
    push_cast at hq hg ⊢
    nlinarith only [hq, hg]
  change ((5130*l*s+phaseSourceFixedGateBound n : ℕ) : ℝ) ≤
    (133193+10260*(1+8*C))*((n : ℝ)+1)^6+10260*C*n*L
  calc
    _ ≤ 5130*(l : ℝ)*T+phaseSourceFixedGateBound n := hlog
    _ ≤ 10260*(n : ℝ)*T+133193*((n : ℝ)+1)^6 := by
      apply add_le_add _ hP
      nlinarith only [mul_le_mul_of_nonneg_right hscale (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5130) hT)]
    _ ≤ 10260*(n : ℝ)*(1+C*(8*(n : ℝ)+L))+133193*((n : ℝ)+1)^6 := by
      apply add_le_add _ le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hL hC)
    _ ≤ _ := by
      nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ hC]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
