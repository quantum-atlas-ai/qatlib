/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic.Balance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Subpolynomial growth for the actual recursively generated lists
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology
open Schrodinger
open UniformSpace (Completion)
variable {M : ℕ}

open SourceTermCount

/-- At fixed positive effective time and precision the optimized
factor grows more slowly than every positive power of m. -/
theorem factor_limit {α T ε : ℝ} (ha : 0 < α) (ht : 0 < T) (he : 0 < ε) :
    Tendsto (fun m : ℕ => orderFactor (qhoOptimalOrder m T ε) (m*T/ε) / (m:ℝ)^α)
      atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℝ =>
      sourceNumTerms (qhoOptimalOrder m T ε) 1 1 m T ε / m^α) atTop (𝓝 0) := by
    simpa only [qhoOptimalOrder,coupledQHOOptimalOrder,mul_one,one_pow] using
      coupledQHO_subpolynomial ha (le_refl (1:ℝ)) ht.le he
  have hu := (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (10*T)⁻¹
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => by unfold orderFactor;positivity) ?_ hu
  refine Eventually.of_forall fun m => ?_
  have hp : 0 < qhoOptimalOrder m T ε := by unfold qhoOptimalOrder;omega
  have hb := Fock.count_lower hp (L := (1:ℝ)^2) (B := 1)
    (y := m) (t := T) (ε := ε) (by norm_num) (by norm_num)
  rw [coupled_factor _ (by norm_num) (by positivity) ht he] at hb
  simp only [one_pow,one_mul,← mul_assoc] at hb
  simp only [Function.comp_apply,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (le_inv_mul_iff₀ (by positivity : 0 < 10*T)).mpr hb

variable {vs : List (Pair M → ℝ)} {C t ε : ℝ}

/-- A family of actual recursive lists subpolynomial in the
certified full-orbit height scale. For fixed data the stated
precision regime holds eventually. -/
theorem recursive_limit (hM : 0 < M) (hl : 0 < vs.length) (hc : 0 < C)
    (hv : Bounded vs C) (ht : 0 < t) (he : 0 < ε) :
    ∃ w : ℕ → List (Gate (Hilbert M)),
      (∀ᶠ m : ℕ in atTop, Schedule vs (depth M C m t ε) C m t ε (w m)) ∧
      ∀ α : ℝ, 0 < α → Tendsto (fun m : ℕ => ((w m).length:ℝ)/(m:ℝ)^α) atTop (𝓝 0) := by
  let A := (vs.length:ℝ)
  let K := 40*C*A^3*((M:ℝ)^4*t)+2*vs.length
  let T := C*((M:ℝ)^4*t)
  have hT : 0 < T := by unfold T;positivity
  have ha : 1 ≤ A := by unfold A;exact_mod_cast hl
  have hn : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hL : (vs.length:ℝ) ≤ A*(M:ℝ)^2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn)
  have H (m : ℕ) : ∃ w, ε ≤ C*m*t →
      Schedule vs (depth M C m t ε) C m t ε w ∧
      (w.length:ℝ) ≤ K * orderFactor (qhoOptimalOrder m T ε) (m*T/ε) := by
    by_cases hr : ε ≤ C*m*t
    · obtain ⟨w,hw,hb⟩ := balanced hM hl ha hL hc hv (by positivity) ht he hr
      refine ⟨w,fun _ => ⟨hw,?_⟩⟩
      unfold coupledOrder qhoOptimalOrder at hb
      rw [show C*m*((M:ℝ)^4*t) = m*T by unfold T;ring] at hb
      exact hb
    exact ⟨[],fun h => (hr h).elim⟩
  choose w hw using H
  have ht' : ∀ᶠ m : ℕ in atTop, ε ≤ C*m*t := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (ε/(C*t)))] with m hm
    rw [show C*m*t = m*(C*t) by ring]
    exact (div_le_iff₀ (by positivity : 0 < C*t)).mp hm
  refine ⟨w,ht'.mono fun m h => (hw m h).1,fun α hα => ?_⟩
  have hf := (factor_limit hα hT he).const_mul K
  rw [mul_zero] at hf
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hf
  filter_upwards [ht'] with m hm
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hw m hm).2 (by positivity)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Symplectic
