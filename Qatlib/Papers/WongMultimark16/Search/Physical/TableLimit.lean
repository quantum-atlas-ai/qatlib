/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.WongMultimark16.Search.Physical.TableOne
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Simultaneous convergence of all color-state arrows in Table 1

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


variable {f g c : (m : ℕ) → Finset (Vertex m)} {u v : ℕ → ℝ}

/-- Three limiting transfers with the common phase restored. -/
def Transfers (p k : ℕ) (f g c : (m : ℕ) → Finset (Vertex m)) (u v : ℕ → ℝ) :=
  Tendsto (fun m => leg (f m) (u m) (firstTime m p k) (start m) (uniform (c m))) atTop (𝓝 0) ∧
  Tendsto (fun m => leg (f m) (u m) (firstTime m p k) (uniform (g m)) (uniform (c m)))
    atTop (𝓝 0) ∧
  Tendsto (fun m => leg (f m) (v m) (lastTime m k) (uniform (c m)) (uniform (f m)))
    atTop (𝓝 0)

/-- The phase-correct transfers hold for every sufficiently large family
with the listed color sizes and clique counts. -/
theorem table_limit (ht : ∀ᶠ m in atTop, TableOne p k q (f m) (g m) (c m))
    (hu : Tuned (firstCenter k) u) (hv : Tuned 1 v) : Transfers p k f g c u v := by
  have hk : 0 < k := ht.exists.choose_spec.2.2.1
  have hs := (ht.and (hu.near hk)).mono
    (fun m h => h.1.transfers h.2 (v m))
  have hb := (rho_limit.mul_const (Real.sqrt q)).const_mul 2
  have hg := (rho_limit.mul_const (Real.sqrt (2*((q:ℝ)+1)))).const_mul 2
  simp only [zero_mul,mul_zero] at hb hg
  have hi := (hu.first_limit p).add hb
  rw [zero_add] at hi
  have h₁ := hg.add hi
  have h₂ := hb.add (hv.final_limit k)
  rw [zero_add] at h₁ h₂
  exact ⟨squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hs.mono fun _ h => h.1) hi,
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hs.mono fun _ h => h.2.1) h₁,
    squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hs.mono fun _ h => h.2.2) h₂⟩

end Qatlib.Papers.WongMultimark16.Search.Physical
