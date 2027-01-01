/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicMinimizers
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp polynomial prefactor for the true physical path minima in Eq. (25)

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
variable {e τ ρ ξ η : ℝ}

/-- Ratio asymptotic with a strictly positive coefficient and real power.
The exponential rate is fixed by the author's action integral. -/
def Law (f : ℕ → ℝ) (s p C : ℝ) :=
  0 < C ∧ Tendsto (fun n : ℕ => f n/((n:ℝ)^p*exp (-(n*s)))) atTop (𝓝 C)

/-- Conventional quotient equal to one in the limit. -/
theorem Law.ratio (h : Law f s p C) :
    Tendsto (fun n : ℕ => f n/(C*(n:ℝ)^p*exp (-(n*s)))) atTop (𝓝 1) := by
  have ht := h.2.div_const C
  rw [div_self h.1.ne'] at ht
  apply ht.congr'
  filter_upwards with n
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

private theorem larger_exponent (h : Law f s p C) (hp : p < r) :
    Tendsto (fun n : ℕ => f n/((n:ℝ)^r*exp (-(n*s)))) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply (h.2.div_atTop ht).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  rw [Function.comp_apply,rpow_sub hn']
  field_simp

/-- The power and the coefficient are each determined by the sequence,
independently of the chosen interior median. -/
theorem Law.unique (h : Law f s p C) (g : Law f s r D) : p = r ∧ C = D := by
  rcases lt_trichotomy p r with ht|ht|ht
  · exact (g.1.ne (tendsto_nhds_unique (larger_exponent h ht) g.2)).elim
  · subst r
    exact ⟨rfl,tendsto_nhds_unique h.2 g.2⟩
  exact (h.1.ne (tendsto_nhds_unique (larger_exponent g ht) h.2)).elim

/-- Every directed median gives the same positive prefactor for the full
cube and the symmetric weight chain. -/
theorem sharp (hw : Wells q t θ φ) (hq : 3 ≤ q)
    (hm : Median q t (weight θ) (weight φ) c (instantonAction q t θ φ/2)) :
    Law (symGap q) (instantonAction q t θ φ) (5/2) (prefactor q t (weight θ) (weight φ) c) ∧
    Law (Detuning.allGap q) (instantonAction q t θ φ) (5/2)
      (prefactor q t (weight θ) (weight φ) c) := by
  have hp : 0 < prefactor q t (weight θ) (weight φ) c :=
    div_pos (kernel_pos hw hq hm.inner) (by norm_num)
  have he := symmetric_limit hw hq hm
  simp only [reduced,gap_scale_eq] at he
  refine ⟨⟨hp,he⟩,hp,he.congr' ?_⟩
  filter_upwards [Detuning.eventually_equal hq] with n hn
  rw [hn.1]

/-- Eq. (25) in its strongest ratio reading for the cubic family, with
the power made explicit. This theorem concerns optimization over the
path and does not identify a fixed scalar crossing with a finite optimizer. -/
theorem equation_25 (hq : 3 ≤ q) :
    ∃ t θ φ c, Wells q t θ φ ∧ 0 < instantonAction q t θ φ ∧
      Median q t (weight θ) (weight φ) c (instantonAction q t θ φ/2) ∧
      ∀ p C : ℝ,
        (Law (symGap q) (instantonAction q t θ φ) p C ↔
          p = 5/2 ∧ C = prefactor q t (weight θ) (weight φ) c) ∧
        (Law (Detuning.allGap q) (instantonAction q t θ φ) p C ↔
          p = 5/2 ∧ C = prefactor q t (weight θ) (weight φ) c) := by
  obtain ⟨t,θ,φ,hw,hp⟩ := Triple.action hq
  obtain ⟨c,hc⟩ := has_median hw hq
  obtain ⟨hl,hr⟩ := sharp hw hq hc
  refine ⟨t,θ,φ,c,hw,hp,hc,?_⟩
  intro p C
  exact ⟨⟨fun h => h.unique hl,by rintro ⟨rfl,rfl⟩; exact hl⟩,
    ⟨fun h => h.unique hr,by rintro ⟨rfl,rfl⟩; exact hr⟩⟩

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
