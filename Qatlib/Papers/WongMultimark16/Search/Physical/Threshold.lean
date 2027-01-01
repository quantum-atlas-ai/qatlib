/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.FirstLoss
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sharp local tuning scales for the full two-stage search

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m p k : ℕ} {R : Finset (Label m)} {F : Finset (Vertex m)}
variable {a b c t γ δ ε β : ℝ} {i : Label m} {v : Vertex m} {x y : Vec m}

variable {f : (m : ℕ) → Finset (Vertex m)} {g u : ℕ → ℝ}

/-- In a neighborhood of the first resonance the first rate has to
be tuned, irrespective of the choice of rate on the final short pulse. -/
theorem Arranged.first_necessary (hf : Arranged p k f) (hp : 0 < p) (hk : 0 < k)
    (hg : Tendsto (fun m : ℕ => (m:ℝ)*g m) atTop (𝓝 (firstCenter k)))
    (hs : Tendsto (fun m => chance (f m) (twoPulses (f m) p k (g m) (u m))) atTop (𝓝 1)) :
    Tuned (firstCenter k) g := by
  apply first_ratio_limit hp hk hg
  apply detuning_necessary hs (first_loss_limit hg p)
  filter_upwards [hf,eventually_near hk hg,eventually_gt_atTop 0] with m h hn hm
  obtain ⟨R,rfl,hr⟩ := h
  exact hr.first_ceiling hm hp hn _

/-- Once the first pulse is tuned, the final physical transfer
requires the ordinary final-stage accuracy. -/
theorem Arranged.last_necessary (hf : Arranged p k f) (hp : 0 < p) (hk : 0 < k)
    (hg : Tuned (firstCenter k) g)
    (hu : Tendsto (fun m : ℕ => (m:ℝ)*u m) atTop (𝓝 1))
    (hs : Tendsto (fun m => chance (f m) (twoPulses (f m) p k (g m) (u m))) atTop (𝓝 1)) :
    Tuned 1 u := by
  have he := (last_loss_limit hk hu).add ((hg.first_limit p).const_mul 2)
  rw [mul_zero,zero_add] at he
  apply last_ratio_limit hk
  apply detuning_necessary hs he
  filter_upwards [hf,hg.near hk,eventually_gt_atTop 0] with m h hn hm
  obtain ⟨R,rfl,hr⟩ := h
  exact hr.final_ceiling hm hp hk hn _

/-- Both rates have a sharp o(M^(-3/2)) window locally, with the times
fixed as in Table 1 and no restriction on the orientation of the marks. -/
theorem Arranged.iff_tuned (hf : Arranged p k f) (hp : 0 < p) (hk : 0 < k)
    (hg : Tendsto (fun m : ℕ => (m:ℝ)*g m) atTop (𝓝 (firstCenter k)))
    (hu : Tendsto (fun m : ℕ => (m:ℝ)*u m) atTop (𝓝 1)) :
    Tendsto (fun m => chance (f m) (twoPulses (f m) p k (g m) (u m))) atTop (𝓝 1) ↔
      Tuned (firstCenter k) g ∧ Tuned 1 u := by
  constructor
  · intro hs
    have ha := hf.first_necessary hp hk hg hs
    exact ⟨ha,hf.last_necessary hp hk ha hu hs⟩
  · exact fun ht => hf.success hp hk ht.1 ht.2

end Qatlib.Papers.WongMultimark16.Search.Physical
