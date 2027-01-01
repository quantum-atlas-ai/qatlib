/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.SimplexEliminate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Full simplex spectral gap and its normalized value

We work with the physical search Hamiltonians of [MeyerWong2015].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.Connectivity14.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n m k : ℕ} {x y t s a b c h d g E r δ ε γ : ℝ}
variable {A H B : Matrix ι ι ℂ} {u v w : EuclideanSpace ℂ ι}

namespace Simplex

variable {i j l o p q : Label m} {u v w z : Vertex m}

variable {f : Vertex m → ℂ} {φ : Label m → ℂ}

/-- The Laplacian kernel consists only of constant functions. -/
theorem kernel (hm : 0 < m)
    (h : weighted (laplacian m) (fun _ => 1) 0 f) :
    ∀ u v, f u = f v := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  apply constant_mode (equation h)
  all_goals
    intro he
    have := congrArg Complex.re he
    simp at this
  all_goals linarith

/-- Nonconstant harmonics induced by the original simplex. -/
def harmonic (φ : Label m → ℂ) (u : Vertex m) := (m:ℂ) * φ u.1 + φ u.2.val

/-- The clique sum of a lifted zero-mean mode. -/
theorem row_harmonic (hφ : ∑ i, φ i = 0) (i : Label m) :
    row (harmonic φ) i = ((m:ℂ)^2-1)*φ i := by
  simp only [row,harmonic,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    arms,nsmul_eq_mul,others,hφ]
  ring

/-- Eigenvalue one is achieved in the full graph. -/
theorem unit_mode (hφ : ∑ i, φ i = 0) :
    weighted (laplacian m) (fun _ => 1) 1 (harmonic φ) := by
  intro u
  rw [laplace,row_harmonic hφ]
  simp only [harmonic,flip,Complex.ofReal_one]
  ring

/-- Difference of two original labels. -/
def contrast (i j p : Label m) : ℂ :=
  (if p = i then 1 else 0) - (if p = j then 1 else 0)

/-- The lifted difference is nonzero at its designated ordered pair. -/
theorem attains (hm : 2 ≤ m) : (1:ℝ) ∈ levels (laplacian m) (fun _ => 1) := by
  have hcard : 0 < Fintype.card (Vertex m) := by rw [card]; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hcard
  let φ := contrast u.1 u.2.val
  have hs : ∑ i, φ i = 0 := by simp [φ,contrast,Finset.sum_sub_distrib]
  refine ⟨one_pos,harmonic φ,?_,unit_mode hs⟩
  intro he
  have hn : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hz := congrArg Complex.re (congrFun he u)
  have hp := u.2.property
  simp [harmonic,φ,contrast,hp,hp.symm] at hz
  linarith

/-- Least positive eigenvalue of the ordinary Laplacian. -/
theorem algebraic (hm : 2 ≤ m) : Gap (laplacian m) 1 := by
  refine ⟨attains hm,?_⟩
  rintro x ⟨hx,f,hf,he⟩
  have hn : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  rcases classify he hf hx.ne' with h | h | h | h <;> linarith

/-- Regular weights rescale the full spectrum. -/
theorem rescale :
    weighted (laplacian m) (fun _ => (m:ℝ)) x f ↔
    weighted (laplacian m) (fun _ => 1) (x*m) f := by
  simp [weighted]

/-- Exact gap of the symmetrically normalized physical Laplacian. -/
theorem normalized_gap (hm : 2 ≤ m) :
    Gap (normalized (laplacian m) (fun _ => (m:ℝ))) (1/(m:ℝ)) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hm
  rw [Gap,normalized_levels _ (fun _ => hp)]
  constructor
  · obtain ⟨_,f,hf,he⟩ := attains hm
    exact ⟨by positivity,f,hf,rescale.mpr (by rwa [div_mul_cancel₀ _ hp.ne'])⟩
  · rintro x ⟨hx,f,hf,he⟩
    exact (div_le_iff₀ hp).mpr ((algebraic hm).2
      ⟨mul_pos hx hp,f,hf,rescale.mp he⟩)

end Simplex

end Qatlib.Papers.Connectivity14.MainResults.Physical
