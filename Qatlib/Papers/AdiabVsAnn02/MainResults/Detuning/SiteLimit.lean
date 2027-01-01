/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Sites
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.RightLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Continuum limit of the adjusted row comparison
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

/-- Lower comparison obtained after charging both incident edges. -/
def rowFloor (n i : ℕ) (s p δ : ℝ) :=
  2*(1-s)*factor n+s*cost 3 n i-(outgoing n i s p δ+incoming n i s p δ)

private theorem mix_limit {A B : ℕ → ℝ}
    (ht : Tendsto S l (𝓝 t)) (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b)) :
    Tendsto (fun n => mix (S n) (A n) (B n)) l (𝓝 (mix t a b)) :=
  (ht.mul ha).add ((ht.const_sub 1).mul hb)

private theorem edges_limit (s : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) (hu : 0 ≤ u)
    (hl : l ≤ atTop) (hx : Tendsto S l (𝓝 u)) :
    Tendsto (fun n : ℕ => forward s p (S n) (1/n)) l (𝓝 (forward s p u 0)) ∧
    Tendsto (fun n : ℕ => backward s p (S n) (1/n)) l (𝓝 (backward s p u 0)) := by
  have he := mesh hl 1
  have hf : Continuous fraction := by unfold fraction; fun_prop
  have ha : Continuous (adjust p) := by unfold adjust;fun_prop
  have hs := ((hf.tendsto 0).comp he).const_mul (2*(1-s))
  have hu' := (ha.tendsto (u-0)).comp (hx.sub he)
  have ht : 0 < adjust p (u-0) := adjust_pos hp (by linarith only [hu])
  exact ⟨((((hs.mul (hx.const_sub 1)).mul_const p).mul ((ha.tendsto u).comp hx)).div
      tendsto_const_nhds (spread_pos hp).ne'),
    ((hs.mul hx).mul_const (1-p)).div (hu'.const_mul (spread p))
      (mul_pos (spread_pos hp) ht).ne'⟩

/-- The two neighboring cutoff weights have a common limit, even for a
moving site converging to a seam of the cutoff. -/
theorem row_limit (s δ : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) (hu : 0 ≤ u)
    (hl : l ≤ atTop) (hi : ∀ᶠ n in l, I n ≤ n)
    (hx : Tendsto (fun n => position n (I n)) l (𝓝 u)) :
    Tendsto (fun n => rowFloor n (I n) s p δ) l
      (𝓝 (mix (cutoff p δ u) (corrected s p u 0) (V 3 s u))) := by
  have hv := hx.sub (mesh hl 1)
  rw [sub_zero] at hv
  have hc := (cutoff_cont p δ).tendsto u
  obtain ⟨ha,hb⟩ := edges_limit s hp hu hl hx
  have hr := mix_limit (hc.comp hx) ha (next_limit hl (tendsto_const_nhds (x := s)) hx)
  have hs := mix_limit (hc.comp hv) hb (prev_limit hl (tendsto_const_nhds (x := s)) hx)
  have hd := ((factor_limit hl).const_mul (2*(1-s))).add ((cost_limit 3 hl hi hx).const_mul s)
  have he := hd.sub (hr.add hs)
  rw [show mix (cutoff p δ u) (corrected s p u 0) (V 3 s u) =
    2*(1-s)*1+s*gSym 3 u-
      (mix (cutoff p δ u) (forward s p u 0) (bond s u)+
       mix (cutoff p δ u) (backward s p u 0) (bond s u)) by
        unfold mix corrected cubic fraction
        rw [← dispersion]
        unfold ActionRate.onsite
        norm_num only [Nat.cast_ofNat]
        ring]
  exact he

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
