/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialWalk15.MainResults.Physical.SparsePrincipal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All marks fail at the true reciprocal principal rate

We study the Hamiltonian and search guarantees of [ChakrabortyEtAl2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialWalk15.MainResults.Physical

open Matrix Filter Set Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open MeasureTheory SimpleGraph
open scoped Classical
namespace Sparse

variable {m n k : ℕ} {a b c d t x ε δ η σ : ℝ}
variable {G : Sample m} {v y z : EuclideanSpace ℂ (Site m)} {i j : Site m}


/-- Probability estimate when starting from the specified uniform
state rather than the principal eigenvector. -/
theorem Controls.reciprocal (h : Controls G v a t) (i : Site m) (r : ℝ) :
    hit G i (1/(a*degree m)) r ≤ 64*small m^48 + 16*small m^7 := by
  have he := h.principal_peak i r
  have hh := search_change h.gap.hermitian h.gap.unit h.aligned.1.2.1 (ket_norm i) h.input
    1 r (-1)
  rw [show bulk G = free (density m) G from rfl,byTop_hit,
    show Fintype.card (Site m) = order m from Fintype.card_fin _,scale_eq h.1,
    div_div] at hh
  have hx := pow_le_pow_left₀ (norm_nonneg _) he 2
  unfold searchProb at hh
  unfold bulk at hx
  rw [mul_pow,← pow_mul] at hx
  refine (sub_le_iff_le_add.mp (abs_le.mp hh).2).trans ?_
  rw [add_comm]
  exact add_le_add (hx.trans_eq (by ring)) (le_of_eq (by ring))

/-- The alternative rate 1/λ₁(A) fails at every vertex and time on the
same sampled graph, in the original threshold range. The eigenpair is
provided, so this assertion cannot hold vacuously. -/
theorem reciprocal_top_failure (he : 0 < ε) :
    Likely (fun _ G => ∃ v l, Principal (G.adjMatrix ℂ) v l ∧ 0 < l ∧
      ∀ i, ∀ r : ℝ, hit G i (1/l) r < ε) := by
  have ht : Tendsto (fun m => 64*small m^48 + 16*small m^7) atTop (𝓝 0) := by
    simpa using ((small_limit.pow 48).const_mul 64).add ((small_limit.pow 7).const_mul 16)
  apply controls.mono
  filter_upwards [ht.eventually (gt_mem_nhds he)] with m hm
  rintro G ⟨v,a,t,hv⟩
  have hp : 0 < a := by linarith [hv.aligned.levels.2.1]
  exact ⟨v,a*degree m,hv.unscaled,mul_pos hp (degree_pos hv.1),fun i r =>
    (hv.reciprocal i r).trans_lt hm⟩

end Sparse

end Qatlib.Papers.SpatialWalk15.MainResults.Physical
