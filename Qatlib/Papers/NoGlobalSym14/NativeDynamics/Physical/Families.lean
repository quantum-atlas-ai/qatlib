/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Rates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Success on growing families with arbitrary marked vertices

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

/-- The distinct neighbor and nonneighbor cells of the paper. No
symmetry assumption, classification, density restriction or auxiliary
spectral bound occurs in the definition. -/
def family (G : (i : ℕ) → SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (N K L M : ℕ → ℕ) : Prop :=
  Tendsto N atTop atTop ∧ ∀ᶠ i in atTop, (G i).IsSRGWith (N i) (K i) (L i) (M i) ∧
    0 < K i ∧ K i + 1 < N i ∧ 0 < M i

/-- A lower bound on density, the only extra growth assumption needed
for the rate in Case 1. -/
def positive_density (N K : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c*N i ≤ K i

omit [∀ i, DecidableEq (V i)] in
/-- Uniform divergence of the degree, from the actual graph parameter
identity and not from a separate assumption. -/
theorem degree_limit (h : family G N K L M) : Tendsto K atTop atTop := by
  have ht : Tendsto (fun i => Real.sqrt (N i) / 2) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp h.1)).atTop_div_const
      (by norm_num)
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (k:ℝ)),h.2] with i hi hh
  obtain ⟨hg,hk,hb,hm⟩ := hh
  exact Nat.cast_le.mp (by linarith only [hi,large_degree hg hk hb hm] : (k:ℝ) ≤ K i)

omit [∀ i, DecidableEq (V i)] in
/-- Scaled mismatch for the first rate also tends to zero on the
denser families of Case 1. -/
theorem density_limit (h : family G N K L M) (hc : positive_density N K) :
    Tendsto (fun i => Real.sqrt (N i) / K i) atTop (𝓝 0) := by
  obtain ⟨c,hc,hk⟩ := hc
  have ht : Tendsto (fun i => ρ (N i) / c) atTop (𝓝 0) := by
    simpa using (rho_limit.comp h.1).div_const c
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ ht
  filter_upwards [hk,h.2] with i hi hh
  obtain ⟨_,h₁,h₂,_⟩ := hh
  have hn : (0:ℝ) < N i := by exact_mod_cast (by omega : 0 < N i)
  rw [ρ]
  field_simp
  rw [Real.sq_sqrt hn.le]
  linarith only [hi]

/-- The error budget controls the whole family if it vanishes after
rescaling by the square root of the true order. -/
theorem family_success (h : family G N K L M) (w : (i : ℕ) → V i)
    (he : Tendsto (fun i => loss (N i) (K i) (M i) (γ i)) atTop (𝓝 0)) :
    Tendsto (fun i => success (G i) (w i) (γ i) (stop (N i))) atTop (𝓝 1) := by
  have hl : Tendsto (fun i => (Real.pi/2*loss (N i) (K i) (M i) (γ i) +
      2*ρ (K i))^2) atTop (𝓝 0) := by
    simpa using ((he.const_mul (Real.pi/2)).add ((rho_limit.comp (degree_limit h)).const_mul 2)).pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hl
  filter_upwards [h.2] with i hi
  obtain ⟨hg,hk,hb,hm⟩ := hi
  rw [Real.norm_eq_abs]
  exact failure_bound hg hk hb hm (w i) _

omit [∀ i, DecidableEq (V i)] in
/-- Equation (7) works uniformly on all growing nontrivial connected
families, including but not restricted to those listed after Eq. (9). -/
theorem second_limit (h : family G N K L M) :
    Tendsto (fun i => loss (N i) (K i) (M i) (gammaC2 (K i) (N i) (M i))) atTop (𝓝 0) := by
  have hl : Tendsto (fun i => 2*ρ (K i) + 4*ρ (N i)) atTop (𝓝 0) := by
    simpa using ((rho_limit.comp (degree_limit h)).const_mul 2).add ((rho_limit.comp h.1).const_mul 4)
  apply squeeze_zero' (Eventually.of_forall fun _ => by unfold loss ρ; positivity) _ hl
  filter_upwards [h.2] with i hi
  exact uniform_loss hi.2.1 hi.2.2.1 hi.2.2.2

/-- The first formula needs only √N/k → 0, a condition implied by
positive density. -/
theorem first_limit (h : family G N K L M)
    (hd : Tendsto (fun i => Real.sqrt (N i) / K i) atTop (𝓝 0)) :
    Tendsto (fun i => loss (N i) (K i) (M i) (gammaC1 (K i))) atTop (𝓝 0) := by
  have hl : Tendsto (fun i => 2*ρ (K i) + 4*Real.sqrt (N i) / K i) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using ((rho_limit.comp (degree_limit h)).const_mul 2).add (hd.const_mul 4)
  apply squeeze_zero' (Eventually.of_forall fun _ => by unfold loss ρ; positivity) _ hl
  filter_upwards [h.2] with i hi
  exact dense_loss hi.1 hi.2.1 hi.2.2.1 hi.2.2.2

/-- Physical success in the dense branch at the time stated by the authors. -/
theorem case_one (h : family G N K L M) (hc : positive_density N K) (w : (i : ℕ) → V i) :
    Tendsto (fun i => success (G i) (w i) (gammaC1 (K i)) (stop (N i))) atTop (𝓝 1) :=
  family_success h w (first_limit h (density_limit h hc))

/-- Physical success in the sparse branch and beyond, at the same time. -/
theorem case_two (h : family G N K L M) (w : (i : ℕ) → V i) :
    Tendsto (fun i => success (G i) (w i) (gammaC2 (K i) (N i) (M i))
      (stop (N i))) atTop (𝓝 1) :=
  family_success h w (second_limit h)

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
