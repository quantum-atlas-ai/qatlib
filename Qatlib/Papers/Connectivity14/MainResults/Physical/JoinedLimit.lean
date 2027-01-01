/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Connectivity14.MainResults.Physical.JoinedActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Asymptotic half-success on the entire joined-clique graph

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

namespace Joined

variable {i j l : Fin m} {p q : Bool} {z : ℂ}

/-- A sequence of search probabilities on an arbitrary family of joined
cliques. It allows the labels and the choice of either convention for the
Hamiltonian to vary with the graph size. -/
def trials (p : ℕ → ℝ) : Prop :=
  ∀ᶠ m in atTop, ∃ i j : Fin m, i ≠ j ∧
    (p m = success (adjacencySearch j i) i ∨ p m = success (laplacianSearch j i) i)

/-- Arbitrarily labeled instances converge to success one half. -/
theorem limit {p : ℕ → ℝ} (hp : trials p) : Tendsto p atTop (𝓝 (1/2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ (tendsto_natCast_atTop_atTop.const_div_atTop (6*Real.pi))
  refine hp.mono fun m h => ?_
  rcases h with ⟨i,j,hij,hp|hp⟩
  · rw [Real.norm_eq_abs,hp]
    exact (actual hij).1
  · rw [Real.norm_eq_abs,hp]
    exact (actual hij).2

/-- Neither choice of the generator can give more than unit success. -/
theorem unit_bound (j i : Fin m) (d : ℝ) : success (generator j i d) i ≤ 1 := by
  have ha := PiLp.norm_apply_le (walk (generator j i d) (time m) (start m)) (false,i)
  rw [walk_norm (hermitian j i d),start_norm (Nat.zero_lt_of_lt i.isLt)] at ha
  unfold success
  exact (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans_eq (one_pow 2)

/-- The scalar shift preserves the marked probability. -/
theorem success_shift (j i : Fin m) :
    success (laplacianSearch j i) i = success (generator j i 1) i := by
  unfold success
  rw [shift_phase _ (((m:ℝ)-1)/m),laplacian_eq,PiLp.smul_apply,norm_smul,phase_norm,one_mul]

/-- Uniform one-shot bounds needed for a fixed number of restarts. -/
theorem interval {p : ℕ → ℝ} (hp : trials p) :
    ∀ᶠ m in atTop, 1/4 ≤ p m ∧ p m ≤ 1 := by
  have low := (limit hp).eventually_const_lt (by norm_num : (1:ℝ)/4 < 1/2)
  refine (low.and hp).mono fun m h => ⟨h.1.le,?_⟩
  rcases h.2 with ⟨i,j,_,h|h⟩
  · rw [h,adjacency_eq]
    exact unit_bound j i 0
  · rw [h,success_shift]
    exact unit_bound j i 1

/-- For independent trials, the probability of k consecutive failures is
eventually at most (3/4)^k, uniformly over k. -/
theorem restart {p : ℕ → ℝ} (hp : trials p) :
    ∀ᶠ m in atTop, ∀ k : ℕ, 1-(3/4:ℝ)^k ≤ 1-(1-p m)^k := by
  refine (interval hp).mono fun m h k => sub_le_sub_left ?_ 1
  exact pow_le_pow_left₀ (sub_nonneg.mpr h.2) (by linarith [h.1]) k

/-- For any fixed confidence level choose the repetition count independently
of graph size. The total evolution time has the stated square-root form. -/
theorem confidence {p : ℕ → ℝ} (hp : trials p) (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ m in atTop,
      1-ε < 1-(1-p m)^k ∧
        k * time m = (k:ℝ)*(Real.pi/2)*Real.sqrt ((Fintype.card (Vertex m):ℝ)/2) := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he (by norm_num : (3:ℝ)/4 < 1)
  refine ⟨k+1, Nat.succ_pos k, (restart hp).mono fun m h => ⟨?_,?_⟩⟩
  · apply lt_of_lt_of_le _ (h (k+1))
    exact sub_lt_sub_left (by rw [pow_succ]; nlinarith [show 0 ≤ (3/4:ℝ)^k by positivity]) 1
  · rw [elapsed, mul_assoc]

end Joined

end Qatlib.Papers.Connectivity14.MainResults.Physical
