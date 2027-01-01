/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.GraphRate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform failure at the printed reciprocal-degree rate

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
variable {V : Type} [Fintype V] [DecidableEq V]
variable {H A B : Matrix V V ℂ} {s w x y z u v : EuclideanSpace ℂ V}
variable {a b c d r t ε σ δ η : ℝ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {n k : ℕ}

/-- Time-independent upper bound at reciprocal degree. -/
def ceilingProb (k n : ℕ) := (k:ℝ)*(ρ n + Real.sqrt (2*ρ n))^2

/-- At every time, for every regular graph and every vertex, the
success probability is bounded by a function of degree and order alone. -/
theorem reciprocal_ceiling (hg : G.IsRegularOfDegree k) (hk : 0 < k) (i : V) (t : ℝ) :
    hit G i (1/k) t ≤ ceilingProb k (Fintype.card V) := by
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hh := fixed_amplitude (scaled_hermitian G k) (scaled_contraction hg hk)
    (initial_norm hn) (scaled_top hg hk) (ket_norm i) (scaled_loopless G k i) t (-1)
  rw [read_ket i (initial V),initial_at,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rho_pos hn)] at hh
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow] at hs
  have ht := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) k)
  rw [mul_left_comm (k:ℝ),scaled_column hg hk,mul_one] at ht
  rw [hit_eq,searchProb]
  exact ht

/-- At fixed degree the bound tends to zero independently of the clock. -/
theorem ceiling_limit (k : ℕ) : Tendsto (ceilingProb k) atTop (𝓝 0) := by
  unfold ceilingProb
  have ht := rho_limit.add (rho_limit.const_mul 2).sqrt
  simpa only [mul_zero,Real.sqrt_zero,zero_add,zero_pow (by decide : 2 ≠ 0)] using (ht.pow 2).const_mul (k:ℝ)

/-- Even graph-dependent and target-dependent stopping times cannot
give constant success in the fixed-degree family of Supplement II. -/
theorem fixed_regular_failure (hk : 0 < k) (hp : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → ∀ (i : Fin n) (t : ℝ), hit G i (1/k) t < a := by
  filter_upwards [(ceiling_limit k).eventually (gt_mem_nhds hp)] with n hn
  intro G _ hg i t
  exact lt_of_le_of_lt (by simpa using reciprocal_ceiling hg hk i t) hn

open MeasureTheory

/-- Any distribution supported on regular graphs, including the uniform
law at each admissible order, eventually assigns zero mass to the event
that some mark and some time attain the requested constant. -/
theorem random_regular_obstruction (hk : 0 < k) (hp : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (F : Ω → SimpleGraph (Fin n)) [∀ i, DecidableRel (F i).Adj],
      (∀ᵐ i ∂μ, (F i).IsRegularOfDegree k) →
      μ {i | ∃ (j : Fin n) (t : ℝ), a ≤ hit (F i) j (1/k) t} = 0 := by
  filter_upwards [fixed_regular_failure hk hp] with n hn
  intro Ω _ μ F _ hf
  refine measure_mono_null ?_ (ae_iff.mp hf)
  rintro i ⟨j,t,ht⟩ hi
  exact (hn (F i) hi j t).not_ge ht

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
