/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A diagonally dominant interval with two fixed local anchor coordinates

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

open Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField (clip clip_dot extend_clip)
variable {J : Set ℝ} {L M R ζ E₀ E₁ : ℝ} {w χ : ℕ → ℝ}
variable {r : ℝ}
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {I J₁ : ℕ → ℕ}
  {X Y : ℕ → ℕ → ℝ} {S T Z A B K₁ K₂ : ℕ → ℝ} {α β γ : ℝ}
open Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
  (margin band nearest nearest_nonneg margin_bounds potential_change)
variable {P : ℕ → Finset ℕ} {F G : ℝ → ℝ}
variable {μ ν p l₀ r₀ : ℝ}
variable {σ D H G₀ W : ℝ} {I₁ I₂ : ℕ → ℕ}

/-- Radius chosen independently of the target accuracy for propagation. -/
private theorem radius_exists (hd : 0 < d) (B : ℝ) :
    ∃ R : ℝ, 1 < R ∧ B ≤ d*R^2 := by
  let s := √(|B|/d)
  have hs : 0 ≤ s := sqrt_nonneg _
  have he : s^2 = |B|/d := sq_sqrt (div_nonneg (abs_nonneg _) hd.le)
  refine ⟨s+2,by linarith only [hs],?_⟩
  have ht : B ≤ d*s^2 := by rw [he,mul_div_cancel₀ _ hd.ne']; exact le_abs_self _
  exact ht.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hs (le_add_of_nonneg_right (by norm_num)) 2) hd.le)

/-- The row sums exceed the energy by at least one mesh throughout a
fixed number of local widths inside the two wells. -/
theorem Branch.forbidden (h : Branch U q t κ S A X) (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    ∃ R : ℝ, 1 < R ∧ ∀ᶠ n in U, ∀ i ≤ n,
      R*widthAt n ≤ nearest (weight θ) (weight φ) (position n i) →
      A n+step n ≤ floorAt q n (whenAt n t (S n)) i := by
  let M := |κ|+1
  obtain ⟨d,C,hd,_,hf⟩ := confining hw hq (by unfold M; positivity : 0 < M)
  obtain ⟨R,hR,hr⟩ := radius_exists hd (M*Triple.bound q+1+1+C)
  refine ⟨R,hR,?_⟩
  filter_upwards [h.low,h.bound,hf.filter_mono h.large,
    (eventually_ge_atTop 1000000).filter_mono h.large] with n hl hm he hn
  have h₀ : 0 < n := by omega
  have ht := hl.ceiling hw hn hm
  obtain ⟨f,hg,_⟩ := hl.near
  intro i hi hu
  have hv := he _ hm f hg i hi
  have hp := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hR.le) (width_pos h₀).le) hu 2) hd.le
  rw [mul_pow,width_sq] at hp
  unfold M at hr
  linarith only [hp,hv,ht,mul_le_mul_of_nonneg_right hr (step_pos h₀).le]

/-- Left and right anchors are rounded towards lower weights. -/
def startAt (n : ℕ) (a R : ℝ) := indexAt n a (R+1)

/-- The inner side of the larger well has a negative local coordinate. -/
def endAt (n : ℕ) (b R : ℝ) := indexAt n b (-(R+1))

/-- Interior rows have both signed distances and their minimum under control. -/
theorem anchor_room (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) (hR : 1 < R) :
    ∀ᶠ n in atTop, endAt n b R ≤ n ∧
      ∀ i, startAt n a R < i → i < endAt n b R →
        R*widthAt n ≤ nearest a b (position n i) ∧
        widthAt n ≤ 1*(position n i-a) ∧ widthAt n ≤ (-1)*(position n i-b) := by
  have hu := zoom_target le_rfl ha.1 (R+1)
  have hv := zoom_target le_rfl hb.1 (-(R+1))
  filter_upwards [interior_right le_rfl hb.2 (zoom_position le_rfl hv),
    hu.eventually (lt_mem_nhds (by linarith : R < R+1)),
    hv.eventually (gt_mem_nhds (by linarith : -(R+1) < -R)),eventually_ge_atTop 1]
    with n hn hi hj hm
  refine ⟨hn.le,?_⟩
  intro i hx hy
  have h₁ := hi.le.trans ((zoom_strict hm a).monotone hx.le)
  have h₂ := ((zoom_strict hm b).monotone hy.le).trans hj.le
  rw [zoom,le_div_iff₀ (width_pos hm)] at h₁
  rw [zoom,div_le_iff₀ (width_pos hm),neg_mul] at h₂
  have hh := le_mul_of_one_le_left (width_pos hm).le hR.le
  exact ⟨le_min (h₁.trans (le_abs_self _)) ((le_neg.mpr h₂).trans (neg_le_abs _)),
    by linarith only [h₁,hh],by linarith only [h₂,hh]⟩

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
