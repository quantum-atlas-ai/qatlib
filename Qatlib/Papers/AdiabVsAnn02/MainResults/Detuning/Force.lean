/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Backward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A separated right segment cannot sustain an exponentially small flux
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

/-- The positive separation, measured in the physical energy units,
forces a uniform lower bound on the flux relative to any trailing square. -/
theorem from_separation (hn : 1000000 ≤ n) (hm : Mode 3 n s x)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (hk : k < j) (hj : j ≤ n)
    (hd : ∀ m, k < m → m ≤ n →
      outgoing n m s p δ+incoming n m s p δ+1/200/n ≤ excess 3 n m s x) :
    x j^2 ≤ 1600*flux n s x k := by
  have hk' : k+1 ≤ n := hk.trans_le hj
  have he := trailing hn hm hp (by positivity : (0:ℝ) ≤ 1/200/n) hj hd hk' (Nat.lt_succ_self k)
  rw [carry,ite_eq_left (show k+1 ≤ j from hk),prevBond,ite_eq_right (Nat.succ_ne_zero _),
    Nat.add_sub_cancel,nextBond] at he
  have h₁ : 1/200/n*x j^2 ≤ scale n*flux n s x k := by
    unfold flux
    linarith only [he,mul_nonneg (incoming_nonneg hp hn hk' hm.time.2 δ) (sq_nonneg (x (k+1)))]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hh : 1 ≤ (n:ℝ)^2 := one_le_pow₀ hn'
  unfold scale at h₁
  field_simp at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_right hh (sq_nonneg (x j))]

/-- Obstructions on cuts with limiting position beyond the first well
are impossible at the fixed scalar time. -/
theorem cut_late (hw : Wells 3 s θ φ) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : 0 < r) (ha : weight θ < a) (ht : Tendsto (fun n => position n (P n)) U (𝓝 a))
    (hb : ∀ᶠ n in U, Bottleneck 3 n s (X n) (I n) (J n) (P n) (exp (n*r))) :
    False := by
  obtain ⟨δ,_,he⟩ := separation hw hU ha ht
  have hz := absorb hU tendsto_const_nhds hr 1600 0
  obtain ⟨n,hn,h,h₁,h₂⟩ := (((eventually_ge_atTop 1000000).filter_mono hU).and
    (hb.and (he.and hz))).exists
  obtain ⟨hm,hj,⟨hi,hk⟩,_,_,hx⟩ := h
  have hh := from_separation hn hm (locations hw).2.1 hk hj (h₁ _ hm)
  rw [pow_zero,mul_zero,exp_zero,mul_one,mul_one] at h₂
  have hg := hk.trans_le hj
  exact hx.not_ge ((hm.product_le (hi.trans hg.le) hj).2.trans (hh.trans
    (mul_le_mul_of_nonneg_right h₂ (hm.flux_pos hg).le)))

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
