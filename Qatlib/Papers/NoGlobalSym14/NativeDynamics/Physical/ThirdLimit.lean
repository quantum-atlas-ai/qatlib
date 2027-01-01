/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.BasisEmbedding
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Negligible amplitude of the third basis vector in dense search

We study the physical search on strongly regular graphs in [JanmarkMeyerWong2014].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical

open SimpleGraph Qatlib.Foundations.GraphModelMath.SrgQuotient
open Matrix Filter Set Qatlib.Papers.Connectivity14.MainResults.Physical
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder
open ScalarModels
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : (i : ℕ) → SimpleGraph (V i)} [∀ i, DecidableRel (G i).Adj]
variable {N K L M : ℕ → ℕ} {T γ p : ℕ → ℝ}

namespace Cells

/-- Third direction as a normalized state of the physical graph. -/
def thirdState {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V) (n k : ℕ) :=
  normalizedEmbed G w k (n-k-1) (perpendicular k (n-k-1)).ofLp

/-- Finite error bound for exactly the e₃ vector from the paper. -/
theorem third_error {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k l m : ℕ}
    (h : G.IsSRGWith n k l m) (hk : 0 < k) (hb : k+1 < n) (hm : 0 < m)
    (w : V) (γ : ℝ) {B t : ℝ} (ht : 0 ≤ t) (hu : t ≤ B * Real.sqrt n) :
    ‖⟪thirdState G w n k,walk (hamiltonian G w γ) t (initial V)⟫_ℂ‖ ≤
      B*loss n k m γ + 2*ρ k := by
  have hp : 0 < n-k-1 := by omega
  let f := inclusion h hk hp w
  have e : thirdState G w n k = f (perpendicular k (n-k-1)) := rfl
  rw [e]
  apply decoupled h hk hb hm _ _ _ γ ht hu
  · rw [f.norm_map,third_norm hk hp]
  · have he : f (start3 n k (n-k-1)) = initial V := include_start h hk hp w
    rw [← he,f.inner_map_map]
    exact (third_orthogonal n k (n-k-1)).1
  · have he : f (ket 0) = ket w := include_mark h hk hp w
    rw [← he,f.inner_map_map]
    exact (third_orthogonal n k (n-k-1)).2

/-- The physical e₃ amplitude tends to zero even though the displayed
coupling can have a nonvanishing relative discrepancy. -/
theorem dense_decoupling (h : family G N K L M) (hc : positive_density N K)
    (w : (i : ℕ) → V i) {B : ℝ}
    (ht : ∀ᶠ i in atTop, T i ∈ Icc 0 (B*Real.sqrt (N i))) :
    Tendsto (fun i => ⟪thirdState (G i) (w i) (N i) (K i),
      walk (hamiltonian (G i) (w i) (gammaC1 (K i))) (T i) (initial (V i))⟫_ℂ) atTop (𝓝 0) := by
  have hu := ((first_limit h (density_limit h hc)).const_mul B).add
    ((rho_limit.comp (degree_limit h)).const_mul 2)
  simp only [mul_zero,add_zero] at hu
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
  filter_upwards [h.2,ht] with i hi ht'
  exact third_error hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 (w i) _ ht'.1 ht'.2

end Cells

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
