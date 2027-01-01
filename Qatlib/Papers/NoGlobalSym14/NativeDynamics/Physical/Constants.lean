/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Scaling
public import Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical.Families
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Asymptotics of the coupling and effective oscillation frequency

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

/-- A vanishing parameter controlled by the true degree. -/
theorem small_limit (h : family G N K L M) :
    Tendsto (fun i => small (N i) (K i) (M i)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => 4/(K i:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (degree_limit h)).const_div_atTop _
  apply squeeze_zero' (Eventually.of_forall fun _ => by unfold small; positivity) _ ht
  filter_upwards [h.2] with i hi
  exact normalization_scale hi.1 hi.2.1 hi.2.2.1 hi.2.2.2

/-- The relative form of the last approximation in (8). -/
theorem factor_limit (h : family G N K L M) :
    Tendsto (fun i => factor (N i) (K i) (L i) (M i)) atTop (𝓝 1) := by
  have ht : Tendsto (fun i => 2/(K i:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (degree_limit h)).const_div_atTop _
  have hu : Tendsto (fun i => factor (N i) (K i) (L i) (M i) - 1) atTop (𝓝 0) := by
    have hb := h.2.mono fun i hi => factor_bound hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
    exact squeeze_zero' (hb.mono fun _ h' => h'.1) (hb.mono fun _ h' => h'.2) ht
  simpa using hu.add_const 1

/-- The two proposed jumping rates have ratio tending to one. -/
theorem rate_limit (h : family G N K L M) :
    Tendsto (fun i => gammaC2 (K i) (N i) (M i) * K i) atTop (𝓝 1) := by
  have ht : Tendsto (fun i => 2/(K i:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (degree_limit h)).const_div_atTop _
  have hu : Tendsto (fun i => gammaC2 (K i) (N i) (M i) * K i - 1) atTop (𝓝 0) := by
    have hb := h.2.mono fun i hi => correction_bound hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
    exact squeeze_zero' (hb.mono fun _ h' => h'.1) (hb.mono fun _ h' => h'.2) ht
  simpa using hu.add_const 1

/-- The factor appearing in the marked amplitude converges to one
on all growing families in the nondegenerate regime. -/
theorem overlap_limit (h : family G N K L M) :
    Tendsto (fun i => overlap (N i) (K i) (L i) (M i)) atTop (𝓝 1) := by
  have ht : Tendsto (fun i => 1/Real.sqrt
      (small (N i) (K i) (M i)+(factor (N i) (K i) (L i) (M i))^2)) atTop (𝓝 1) := by
    have hs := ((small_limit h).add ((factor_limit h).pow 2)).sqrt
    simpa using hs.inv₀ (by norm_num)
  refine ht.congr' ?_
  filter_upwards [h.2] with i hi
  obtain ⟨_,hk,hb,hm⟩ := hi
  exact (overlap_eq (by omega) hk hm _).symm

/-- The first and second replacements of C on page four are both
relative approximations under actual graph hypotheses. -/
theorem normalization (h : family G N K L M) :
    Tendsto (fun i => coefficient (K i) (L i) (M i) /
      (1 / Real.sqrt (1+((M i:ℝ)*N i)^2/(K i:ℝ)^3))) atTop (𝓝 1) ∧
    Tendsto (fun i => coefficient (K i) (L i) (M i) /
      ((K i:ℝ)*Real.sqrt (K i)/((M i:ℝ)*N i))) atTop (𝓝 1) := by
  constructor
  · have ht : Tendsto (fun i => overlap (N i) (K i) (L i) (M i) *
        Real.sqrt (1+small (N i) (K i) (M i))) atTop (𝓝 1) := by
      simpa using (overlap_limit h).mul ((small_limit h).const_add 1).sqrt
    refine ht.congr' ?_
    filter_upwards [h.2] with i hi
    obtain ⟨_,hk,hb,hm⟩ := hi
    exact (intermediate_eq (by omega) hk hm _).symm
  refine (overlap_limit h).congr (fun i => ?_)
  rw [overlap,case2Overlap,div_div_eq_mul_div]
  ring

/-- The half-gap of the source's effective model is asymptotic to
one over the square root of the graph order. -/
theorem frequency_limit (h : family G N K L M) :
    Tendsto (fun i => case2HalfGap (gammaC2 (K i) (N i) (M i))
      (coefficient (K i) (L i) (M i)) (N i) (K i) (M i) * Real.sqrt (N i)) atTop (𝓝 1) := by
  have ht := (rate_limit h).mul (overlap_limit h)
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [h.2] with i hi
  obtain ⟨_,hk,hb,_⟩ := hi
  have hn : (0:ℝ) < N i := by exact_mod_cast (by omega : 0 < N i)
  have hp : (0:ℝ) < K i := by exact_mod_cast hk
  rw [overlap,← case2_overlap_halfGap_relation _ _ _ _ hn hp,case2HalfGap]
  field_simp

end Qatlib.Papers.NoGlobalSym14.NativeDynamics.Physical
