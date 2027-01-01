/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.SingleClock
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The measured packed trace and the two legs of Figure 5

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

variable {r s : ℝ}

/-- Uniform single-stage trace of the packed case throughout its
correct tuning window. -/
theorem packed_curve {f : (m : ℕ) → Finset (Vertex m)} {g : ℕ → ℝ}
    (hf : ∀ᶠ m in atTop, ∃ (i : Label m) (v : Vertex m), v.1 ≠ i ∧ f m = packed i v)
    (hg : FullTuned g) (ha : 0 < a) :
    ∀ᶠ m in atTop, ∀ s ∈ Icc (0:ℝ) 1,
      |oneSample (f m) 1 (g m) s - Real.sin (s*(Real.pi/2))^2| < a := by
  have he := ((hg.error.add (rho_limit.pow 2)).add
    (rho_limit.add ((rho_limit.pow 2).const_mul 2))).const_mul 2
  simp only [show (0:ℝ)^2 = 0 by norm_num,mul_zero,zero_add] at he
  filter_upwards [hf,he.eventually_lt_const ha,eventually_gt_atTop 0] with m h ht hm
  obtain ⟨i,v,hv,hf⟩ := h
  rw [hf]
  intro s hs
  have ht' := fraction (show 0 ≤ lastTime m 1 by unfold lastTime ρ; positivity) hs
  have hz := rotation_read (contract (packed i v)) (full_path hm hv (g m) ht')
  have hc := last_clock hm (show 0 < 1 by decide)
  rw [lastCoupling,Nat.cast_one,Real.sqrt_one,one_mul] at hc
  rw [mul_left_comm _ s,hc,packed_club,club_norm hm,mul_one] at hz
  exact (one_read hm (hz.trans (add_le_add le_rfl (full_input hm hv)))).trans_lt ht

/-- Setting the second clock to zero recovers exactly the first-pulse walk. -/
theorem first_sample (F : Finset (Vertex m)) (p k : ℕ) (a b s : ℝ) :
    sample F p k a b s 0 =
      chance F (walk (generator F a) (s*firstTime m p k) (start m)) := by
  have hz : ∀ x : Vec m, walk (generator F b) 0 x = x := by
    intro x
    rw [walk,hamiltonianEvolution_zero,map_one]
    rfl
  rw [sample,partialChance,zero_mul,hz]

/-- At both deadlines the sample is the two-pulse measurement. -/
theorem final_sample (F : Finset (Vertex m)) (p k : ℕ) (a b : ℝ) :
    sample F p k a b 1 1 = chance F (twoPulses F p k a b) := by
  rw [sample,partialChance,one_mul,one_mul,twoPulses]

/-- In the first pulse the marked probability vanishes uniformly. On
the second pulse it follows the sine-squared curve. -/
theorem Arranged.trace {g u : ℕ → ℝ} {f : (m : ℕ) → Finset (Vertex m)}
    (h : Arranged p k f) (hp : 0 < p) (hk : 0 < k)
    (hg : Tuned (firstCenter k) g) (hu : Tuned 1 u) (ha : 0 < a) :
    ∀ᶠ m in atTop, ∀ s ∈ Icc (0:ℝ) 1,
      sample (f m) p k (g m) (u m) s 0 < a ∧
      |sample (f m) p k (g m) (u m) 1 s - Real.sin (s*(Real.pi/2))^2| < a := by
  filter_upwards [h.profile hp hk hg hu ha] with m he
  intro s hs
  have hi := he s hs 0 (by simp)
  have ho := he 1 (by simp) s hs
  simp [Qatlib.Papers.WongMultimark16.Search.Physical.profile] at hi ho
  exact ⟨(le_abs_self _).trans_lt hi,ho⟩

end Qatlib.Papers.WongMultimark16.Search.Physical
