/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.InitialDirections
public import Qatlib.Papers.WongMultimark16.Search.Physical.FinalDirections
public import Qatlib.Papers.WongMultimark16.Search.Physical.TableLimit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two actual pairs of eigenstate directions in Table 1

We analyze the continuous-time search of [WongMultimark2016] in the full vertex space.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.WongMultimark16.Search.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.Connectivity14.MainResults.Physical.Simplex
variable {m n s d k : ℕ} {i : Label m} {u v : Vertex m} {γ : ℝ}
variable {p q : ℕ} {F G B : Finset (Vertex m)} {a b β : ℝ}


/-- Two pairs of physical eigenvectors close to the displayed states.
The initial and terminal pairs are allowed their own energy windows. -/
def ColorDirections (p k : ℕ) (γ a : ℝ) (F G B : Finset (Vertex m)) :=
  Directions (generator F γ) (-(m*γ)) (firstCoupling m p k)
    (a/2*firstCoupling m p k) a (uniform G) (uniform B) ∧
  Directions (generator F (1/m)) (-1) (lastCoupling m k)
    (a/2*lastCoupling m k) a (uniform F) (uniform B)

/-- For any relative tolerance the same instance has both pairs. -/
theorem table_directions {g : ℕ → ℝ} (hs : tableCounts p k) (hp : 0 < p) (hk : 0 < k)
    (hg : Tuned (firstCenter k) g) (q : ℕ) (ha : 0 < a) (hc : a ≤ 1/2) :
    ∀ᶠ m : ℕ in atTop, ∀ F G B : Finset (Vertex m), TableOne p k q F G B →
      ColorDirections p k (g m) a F G B := by
  have hi := initial_directions hs hp hk hg (half_pos ha) (by linarith)
  have ho := final_directions hk (half_pos ha) (by linarith)
  have hh := ((rho_limit.mul_const (Real.sqrt (2*((q:ℝ)+1)))).const_mul 2).add
    ((rho_limit.mul_const (Real.sqrt q)).const_mul 2)
  simp only [zero_mul,mul_zero,zero_add] at hh
  filter_upwards [hi,ho,eventually_ge_atTop (k+2),hh.eventually_lt_const (half_pos ha)]
    with m h₁ h₂ hm he
  intro F G B ht
  obtain ⟨hu,R,hr,h,hb⟩ := ht.endpoints
  refine ⟨((h₁ R F hr h).change hu hb).mono (by linarith),?_⟩
  have hp' : 0 < R.card := by rw [hr]; exact hp
  have hs' : tableCounts R.card k := by rw [hr]; exact hs
  have hv := h₂ R F hp' h (h.coherent hs' hm)
  have hx : ‖uniform F-uniform F‖ ≤ 0 := by simp
  refine (hv.change hx hb).mono ?_
  linarith [(norm_nonneg _).trans hu]

/-- The formulation for numbered families with arbitrary bridge placements. -/
theorem table_families {g : ℕ → ℝ} {f u v : (m : ℕ) → Finset (Vertex m)}
    (ht : ∀ᶠ m in atTop, TableOne p k q (f m) (u m) (v m))
    (hs : tableCounts p k) (hg : Tuned (firstCenter k) g) (ha : 0 < a) (hc : a ≤ 1/2) :
    ∀ᶠ m in atTop, ColorDirections p k (g m) a (f m) (u m) (v m) := by
  obtain ⟨m₀,hm⟩ := ht.exists
  have hd := table_directions hs hm.2.1 hm.2.2.1 hg q ha hc
  filter_upwards [ht,hd] with m h₁ h₂
  exact h₂ _ _ _ h₁

end Qatlib.Papers.WongMultimark16.Search.Physical
