/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Force
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.FirstPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exclusion of every exponentially severe cut at exactly the scalar switching time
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

/-- A cut converging to the first well cannot support an exponential separation. -/
theorem cut_early (hw : Wells 3 s θ φ) (hU : (U : Filter ℕ) ≤ atTop) (hr : 0 < r)
    (hi : Tendsto (fun n => position n (I n)) U (𝓝 (weight θ)))
    (ht : Tendsto (fun n => position n (P n)) U (𝓝 (weight θ)))
    (hb : ∀ᶠ n in U, Bottleneck 3 n s (X n) (I n) (J n) (P n) (exp (n*r))) :
    False := by
  have hm := hb.mono fun _ h => h.1
  have hk := hb.mono fun _ h => h.2.2.1.2.trans_le h.2.1
  have h₁ := short_left hU (half_pos hr) hm hw.1.2 (locations hw).1 hi ht
    (hb.mono fun _ h => h.2.2.1.1)
  have h₂ := left_square hU (tendsto_const_nhds (x := s)) hw.1.2 hm hk (half_pos hr)
  obtain ⟨n,h,ha,hc⟩ := (hb.and (h₁.and h₂)).exists
  obtain ⟨hx,hj,⟨hl,hv⟩,_,_,he⟩ := h
  have hh := ha.trans (mul_le_mul_of_nonneg_left hc (exp_pos _).le)
  rw [← mul_assoc,← exp_add,show (n:ℝ)*(r/2)+n*(r/2)=n*r by ring] at hh
  exact he.not_ge ((hx.product_le (hl.trans (hv.trans_le hj).le) hj).1.trans hh)

/-- The right-hand energy shift and the short left-side comparison
together rule out every possible cut at the scalar switching time. -/
theorem no_cut (hw : Wells 3 s θ φ) (hU : (U : Filter ℕ) ≤ atTop) (hr : 0 < r)
    (hb : ∀ᶠ n in U, Bottleneck 3 n s (X n) (I n) (J n) (P n) (exp (n*r))) :
    False := by
  have hh := bottleneck_limit hw le_rfl hU hr (S := fun _ => s) hb
  have hl := hb.mono fun _ h => h.2.2.1.1
  have hg := hb.mono fun _ h => (h.2.2.1.2.trans_le h.2.1).le
  obtain ⟨a,_,ha⟩ := site_limit hU hg
  rcases (limit_order hh.2.1 ha hl).eq_or_lt with he|he
  · subst a
    exact cut_early hw hU hr hh.2.1 ha hb
  exact cut_late hw hU hr he ha hb

/-- At q=3 and the exact scalar switch the physical gap is eventually larger
than or equal to every fixed positive-rate exponential decay scale. -/
theorem fixed_lower (hw : Wells 3 s θ φ) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, exp (-(n*r)) ≤ symGapAt 3 n s := by
  apply all_limits
  intro U hU
  rcases U.em (fun n : ℕ => symGapAt 3 n s < exp (-(n*r))) with hg|hg
  · have ht := absorb hU tendsto_const_nhds (half_lt_self hr) 4 4
    have he : ∀ᶠ n in U, ∃ x i j k, Bottleneck 3 n s x i j k (exp (n*(r/2))) := by
      filter_upwards [(eventually_ge_atTop 4).filter_mono hU,ht,hg] with n hn hh hg'
      refine bottleneck_exists hn le_rfl ⟨hw.1.1.le,hw.1.2⟩ (exp_pos _).le ?_
      have hp := symmetric_positive_at (le_refl 3) (by omega : 3 ≤ n) hw.1.2.le
      apply (mul_le_mul_of_nonneg_right hh hp.le).trans_lt
      rw [exp_neg] at hg'
      have ht' := mul_lt_mul_of_pos_left hg' (exp_pos ((n:ℝ)*r))
      rwa [mul_inv_cancel₀ (exp_pos _).ne'] at ht'
    obtain ⟨X,hx⟩ := ActionRate.select he
    obtain ⟨I,hi⟩ := ActionRate.select hx
    obtain ⟨J,hj⟩ := ActionRate.select hi
    obtain ⟨K,hk⟩ := ActionRate.select hj
    exact (no_cut hw hU (half_pos hr) hk).elim
  exact hg.mono fun _ h => le_of_not_gt h

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
