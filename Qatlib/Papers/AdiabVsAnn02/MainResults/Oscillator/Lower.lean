/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.CostLoss
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A reverse min-max comparison for both ordered levels
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

variable {U : Ultrafilter ℕ} {S X Y : ℕ → ℝ} {I J : ℕ → ℕ}
open ActionRate (all_choices compact_limit select)

/-- Safe physical matrices have both scaled levels at least one. -/
theorem Safe.value_ge (hs : Safe n s β) (q : Bool) : 1 ≤ value q n s β := by
  obtain ⟨F,G,h⟩ := attaining hs.inside.2 n β
  obtain ⟨hh,ht⟩ := h _ _ _ (first_mode q)
  exact hh.ge.trans ((hs.majorizes _).trans ht)

/-- The reverse comparison gives one finite lower estimate, independent
of which pair of exact physical eigenvectors witnesses the ordered gap. -/
theorem Window.scalar_bound (w : Window U S α β) (q : Bool) (he : 0 < ε) (hu : ε ≤ 1) :
    ∀ᶠ n in U, scalar q α β ≤ (inflate ε+2*ε*scalar q α β)*value q n (S n) β := by
  filter_upwards [w.safe,w.transfer he hu] with n hs hx
  obtain ⟨c,hc,ht⟩ := hx
  obtain ⟨F,G,hv⟩ := attaining hs.inside.2 n β
  have hp := zero_le_one.trans (scalar_ge w.high q)
  have hi := inflate_pos he.le
  let V := value q n (S n) β
  have hV : 0 ≤ V := zero_le_one.trans (hs.value_ge q)
  suffices scalar q α β*(1-2*ε*V) ≤ inflate ε*V by
    change _ ≤ _*V
    linarith only [this]
  by_cases hm : 0 < 1-2*ε*V
  · apply (le_div_iff₀ hm).mp
    apply scalar_le
    refine ⟨actualGrid n,c,project n (S n) ε F,project n (S n) ε G,_,hc,
      (ht F).1,(ht G).1,hm,?_⟩
    intro a b hab
    obtain ⟨h₁,h₂⟩ := hv q a b hab
    obtain ⟨_,hl,hr⟩ := ht (a • F+b • G)
    rw [← project_linear,div_mul_cancel₀ _ hm.ne']
    rw [h₁] at hl
    exact ⟨(sub_le_sub_left (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*ε)) 1).trans hl,
      hr.trans (mul_le_mul_of_nonneg_left h₂ hi.le)⟩
  exact (mul_nonpos_of_nonneg_of_nonpos hp (le_of_not_gt hm)).trans (mul_nonneg hi.le hV)

/-- The limiting lower bound holds throughout each converging scaled
parameter window, without a choice of a unique finite minimizer. -/
theorem Window.lower (w : Window U S α β) (h : L < scalar q α β) :
    ∀ᶠ n in U, L < value q n (S n) β := by
  let f := fun ε => (inflate ε+2*ε*scalar q α β)*L
  have hf : Continuous f := by unfold f inflate;fun_prop
  have hh : f 0 = L := by simp [f,inflate]
  have ht := hf.tendsto 0
  rw [hh] at ht
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hu : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,he,h₁,h₂⟩ := (hp.and (hu.and
    ((ht.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds))).exists
  have hs := zero_le_one.trans (scalar_ge w.high q)
  filter_upwards [w.scalar_bound q he h₁.le] with n hn
  exact lt_of_mul_lt_mul_left (h₂.trans_le hn)
    (add_nonneg (inflate_pos he.le).le (by positivity))

/-- Convergence of the individual physical levels, including their
common reference energy, for arbitrary finite limiting detuning. -/
theorem Window.limit (w : Window U S α β) (q : Bool) :
    Tendsto (fun n => value q n (S n) β) U (𝓝 (scalar q α β)) :=
  tendsto_order.2 ⟨fun _ h => w.lower h,fun _ h => w.upper h⟩

/-- The scaled split of the true ordered spectrum, expressed using only
the potential, kinetic coefficient and scalar variational levels. -/
theorem split_limit (hU : (U : Filter ℕ) ≤ atTop)
    (ha : Tendsto (fun n => offset n (S n)) U (𝓝 α)) :
    Tendsto (fun n => bushGapAt n (S n)/core n) U (𝓝 (splitting α)) := by
  have w : Window U S α (shiftBy α) := ⟨hU,ha,shift_high _⟩
  exact ((w.limit true).sub (w.limit false)).congr' (Eventually.of_forall fun _ => difference _ _ _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
