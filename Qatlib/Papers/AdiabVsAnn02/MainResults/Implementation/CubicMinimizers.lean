/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicSqueeze
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.AllMinimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform inverse-square error for every physical minimizing time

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

/-- A scalar estimate with a constant on every cofinal ultrafilter gives
one eventual bound for the entire sequence. -/
theorem uniform_majorant (hy : ∀ n, 0 ≤ g n)
    (h : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in U, f n ≤ C*g n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, f n ≤ C*g n := by
  by_contra he
  have hf (m : ℕ) : ∃ n, m ≤ n ∧ ((m:ℝ)+1)*g n < f n := by
    by_contra! hh
    exact he ⟨(m:ℝ)+1,by positivity,eventually_atTop.mpr ⟨m,hh⟩⟩
  choose I hi he' using hf
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have ht : Tendsto I U atTop := (tendsto_atTop_mono hi tendsto_id).mono_left hU
  obtain ⟨C,_,hc⟩ := h (U.map I) (by rw [Ultrafilter.coe_map]; exact ht)
  rw [Ultrafilter.coe_map,eventually_map] at hc
  have hv := ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_left hU).eventually (eventually_ge_atTop C)
  obtain ⟨n,hn,hg⟩ := (hc.and hv).exists
  exact (he' n).not_ge (hn.trans (mul_le_mul_of_nonneg_right
    (hg.trans (le_add_of_nonneg_right zero_le_one)) (hy _)))

/-- Select a maximally displaced minimizer, allowing ties. -/
theorem farthest (q n : ℕ) (x : ℝ) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, symGapAt q n s = symGap q n ∧
      ∀ y ∈ Set.Icc (0:ℝ) 1, symGapAt q n y = symGap q n → |y-x| ≤ |s-x| := by
  obtain ⟨z,hz,he⟩ := symmetric_attains q n
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := 1)).inter_right (isClosed_eq (symmetric_continuous q n)
    (continuous_const (y := symGap q n)))
  obtain ⟨s,hs,hh⟩ := hc.exists_isMaxOn ⟨z,hz,he⟩
    (f := fun y => |y-x|) (by fun_prop)
  exact ⟨s,hs.1,hs.2,fun _ hy hg => hh ⟨hy,hg⟩⟩

/-- Uniform control around the explicit resonant shift, simultaneously
for minimizers on the symmetric subspace and on the full cube. -/
theorem optimal_times (hw : Wells q t θ φ) (hq : 3 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc (0:ℝ) 1,
      symGapAt q n s = symGap q n ∨ Detuning.allGapAt q n s = Detuning.allGap q n →
      |s-(t+crossing q t (weight θ) (weight φ)/n)| ≤ C/(n:ℝ)^2 := by
  let x := fun n => whenAt n t (crossing q t (weight θ) (weight φ))
  choose T ht he using (fun n => farthest q n (x n))
  have hh : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |T n-x n| ≤ C*step n^2 := by
    apply uniform_majorant (fun n => sq_nonneg (step n))
    intro U hU
    obtain ⟨S,hs⟩ := ActionRate.select (((minimizing_times hw hq).filter_mono hU).mono
      fun n hn => hn _ (ht n) (he n).1)
    obtain ⟨X,hp⟩ := ActionRate.select hs
    obtain ⟨κ,A,B,Y,h⟩ := physical hU (hp.mono fun _ hn => hn.1)
    obtain ⟨⟨hl,_⟩,hr,_⟩ := h.matching hw hq
    obtain ⟨C,hc,hd⟩ := hl.shift hr (drift_lt hw hq)
    refine ⟨C,hc,?_⟩
    filter_upwards [hp,hd] with n hn hm
    rw [hn.2] at hm
    exact hm
  obtain ⟨C,hc,h⟩ := hh
  refine ⟨C,hc,?_⟩
  filter_upwards [h,Detuning.eventually_equal hq] with n hn hm
  intro s hs hg
  have hv := ((he n).2 s hs (hg.elim id (hm.2 s hs).mp)).trans hn
  simpa only [x,whenAt,step,one_mul,inv_pow,div_eq_mul_inv,
    mul_comm ((n:ℝ)⁻¹)] using hv

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
