/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale.Thin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Collapse to the final layer when the boundary thickness tends to zero
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale

open Real Coherent Tunneling Matrix Finset BushGap Critical
variable {n i j k : ℕ} {s t u v : ℝ}

open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b r h d z ε δ : ℝ}
  {S : ℕ → ℝ} {I J : ℕ → ℕ}
variable {w y : ℝ}
variable {m p q : ℕ} {M E L g : ℝ} {b₀ c₀ : Fin 2}
open ActionRate (select compact_limit)
variable {D A B X₀ Y₀ F G H Z : ℕ → ℝ}
  {K P Q : ℕ → ℕ} {C R T : ℕ → Fin 2} {X Y : ℕ → Shape} {x : ℝ}
open Bifurcation

/-- Away from the final layer both root configurations cost at least one. -/
theorem block_before_last (hs : s ∈ Set.Ico (0:ℝ) 1) (hi : i < n) :
    drive s*n+s ≤ block n i s := by
  have hn := size_pos n
  have hi' : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  have ht : 0 ≤ argument n i := by
    apply nonneg_of_mul_nonneg_right _ hn
    rw [argument_eq];linarith only [hi']
  have hh := radial_increment hs.2 0 (argument n i)
  have h₀ : radial s 0 = 1-s := by
    rw [radial,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,sqrt_sq
      (sub_nonneg.mpr hs.2.le)]
  rw [h₀,sub_zero,abs_of_nonneg (mul_nonneg hs.1 ht)] at hh
  have he := mul_le_mul_of_nonneg_left hh hn.le
  rw [block,localBase,drive]
  linarith only [he,congrArg (fun a => s*a) (argument_eq n i)]

/-- When the field width tends to zero, every enlarged low row must
eventually be the last layer. -/
theorem last_only (g : Boundary U S X₀ Y₀ X) (hi : Soft U S (fun _ => 1) X I)
    (ht : Tendsto (thickness S) U (𝓝 0)) : ∀ᶠ n in U, I n = n := by
  have he := ((end_thin g hi (limited ht)).vanish ht).add g.setup.small
  rw [zero_add] at he
  filter_upwards [g.setup.modes,hi,he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    g.time.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with n hn ⟨hv,b,hb⟩ hh hs
  apply hv.eq_of_not_lt
  intro hl
  have hu := thin_hops hn.path hv b
  have hx := block_before_last hn.path.time hl
  have hg := ground_last hn.ground
  rw [site,energy] at hb
  unfold thickness at hh
  linarith only [hu,hx,hg,hb,hh,hs]

/-- A single low layer needs only the root edge to control the gap. -/
theorem narrow_lower (g : Boundary U S X₀ Y₀ X) (e : Packet U S (fun _ => 1) X Y P I J C)
    (ht : Tendsto (thickness S) U (𝓝 0)) : Sharp U S (fun _ => 1) := by
  obtain ⟨r,hr⟩ := thin_roots g e.sites.2.1 (limited ht)
  have hj := last_only g e.sites.1 ht
  apply e.assemble (end_excess g e) (le_max_right r 1) _ zero_le_one
  · filter_upwards [e.data,hj] with n hn hp
    have hv : J n = P n := (hn.last.1.trans hp.ge).antisymm (hn.left.trans hn.right)
    rw [hv,length,sub_self,zero_add,one_pow,one_mul,one_mul]
    exact hn.pin.band.path.root
  · filter_upwards [e.ordered,hj] with n ⟨h₁,h₂,h₃⟩ hp
    intro k hk hk'
    omega
  filter_upwards [e.ordered,hj,hr,g.setup.modes] with n ⟨h₁,h₂,h₃⟩ hp he hn
  intro k hk hk'
  have hh : k = I n := by omega
  subst k
  exact (root_step hn (h₂.trans h₃) (C n) 1).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (he.trans (le_max_left _ _))) (hn.pos _ _).le)

end Qatlib.Papers.AdiabVsAnn02.MainResults.BushScale
