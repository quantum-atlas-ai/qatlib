/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.Runtime
public import Qatlib.Papers.WongMultimark16.Search.Physical.FullWindow
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Marked counts, high success and elapsed physical time on the same walks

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

namespace Timing

variable {f : (m : ℕ) → Finset (Vertex m)} {g h : ℕ → ℝ}

/-- Fixed sparse layouts, including arbitrary same-clique k and the
other four two-mark placements. Both intervals are charged. -/
theorem sparse (hf : Arranged p k f) (hp : 0 < p) (hk : 0 < k)
    (hg : Tuned (firstCenter k) g) (hh : Tuned 1 h) :
    (∀ᶠ m in atTop, (f m).card = p*k) ∧
    Tendsto (fun m => chance (f m) (run (generator (f m)) (both m p k (g m) (h m))
      (start m))) atTop (𝓝 1) ∧
    Asymptotics.IsTheta atTop (fun m => elapsed (both m p k (g m) (h m)))
      (fun m => (Fintype.card (Vertex m):ℝ) ^ (3/4:ℝ)) := by
  refine ⟨?_,hf.success hp hk hg hh,two_order hp k g h⟩
  filter_upwards [hf] with m hm
  obtain ⟨R,rfl,hr⟩ := hm
  exact hr.count

/-- Figures 6a, 7a and 7b and arbitrary placements with the same
fixed number of marks in every clique. -/
theorem distributed (hk : 0 < k) (hf : ∀ᶠ m in atTop, Layout Finset.univ (f m) k)
    (hg : Tuned 1 g) :
    (∀ᶠ m in atTop, (f m).card = k*(m+1)) ∧
    Tendsto (fun m => chance (f m) (run (generator (f m)) (single m k (g m))
      (start m))) atTop (𝓝 1) ∧
    Asymptotics.IsTheta atTop (fun m => elapsed (single m k (g m)))
      (fun m => (Fintype.card (Vertex m):ℝ) ^ (1/4:ℝ)) := by
  refine ⟨?_,all_active hk hf hg,one_order hk g⟩
  filter_upwards [hf] with m h
  rw [h.count,Finset.card_univ,Nat.mul_comm]
  simp [Label]

/-- Figure 6b gives the same elapsed-time order as Figure 6a, in its
different rate window. -/
theorem clustered
    (hf : ∀ᶠ m in atTop, ∃ (i : Label m) (v : Vertex m), v.1 ≠ i ∧ f m = packed i v)
    (hg : FullTuned g) :
    (∀ᶠ m in atTop, (f m).card = m+1) ∧
    Tendsto (fun m => chance (f m) (run (generator (f m)) (single m 1 (g m))
      (start m))) atTop (𝓝 1) ∧
    Asymptotics.IsTheta atTop (fun m => elapsed (single m 1 (g m)))
      (fun m => (Fintype.card (Vertex m):ℝ) ^ (1/4:ℝ)) := by
  refine ⟨?_,?_,one_order (by decide) g⟩
  · filter_upwards [hf] with m h
    obtain ⟨i,v,hv,hf⟩ := h
    rw [hf,packed_card hv]
  simp_rw [execute_one,lastTime,show ρ 1 = 1 by simp [ρ],mul_one]
  exact packed_success hf hg

end Timing

end Qatlib.Papers.WongMultimark16.Search.Physical
