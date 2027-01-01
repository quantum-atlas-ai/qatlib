/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FilterWindow.Prefix
public import Qatlib.Papers.QImagTime19.MainResults.OutsideTest
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Full trace-norm accuracy of reduced states at high temperature
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FilterWindow

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (Away)
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op mean overlap)
open Qatlib.Papers.QImagTime19.MainResults.FilterWord (supports updates path keep)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction (Load schedule touches)
open Qatlib.Papers.QImagTime19.MainResults.LayerGeometry (Diameter)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)

variable {N d m n k r w L v : ℕ} {S T : Finset (Fin N)}
  {p : Fin N ↪ (Fin d → ℤ)} {s : Fin L → Finset (Fin N)}
  {A : Op N} {ψ : State (Bits N)} {τ β : ℝ}

variable [NeZero m] {F : Fin m → Finset (Fin N)} {H : Fin m → Op N}

/-- The same truncated evolution works for the entire reduced matrix,
including its off-diagonal elements in the original wire coordinates. -/
theorem trace_error (hn : 0 < n) (hk : 0 < k) (hr : 0 < r)
    (ht : 192*k*r*|β| ≤ 1) (hF : Incidence F r) (hL : L ≤ n*m)
    (hf : ∀ i, (F i).card ≤ k) (hd : ∀ i, Diameter p (F i) w)
    (hs : ∀ i, Supported (F i) (H i)) (hH : ∀ i, ‖H i‖ ≤ 1)
    (hψ : ‖ψ‖ = 1) (hp : ProductClustering.Product ψ) (S : Finset (Fin N)) (v : ℕ) :
    let T := block p S v w
    traceDist (marginal S (trotterSeq H (β/n) ψ L))
      (marginal S (trotterSeq (restrict F T H) (β/n) ψ L)) ≤ 2*2^S.card/2^v := by
  intro T
  rw [marginal_eq,marginal_eq]
  apply OutsideTest.test_bound
  intro X _ _ hX
  rw [Matrix.mul_sub,Matrix.trace_sub,FilterIdentity.test,FilterIdentity.test]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact prefix_bound hn hk hr ht hF hL hf hd hs hH hψ hp
    (S:=S) (A:=lift (splitSites S) X) ⟨X,rfl⟩ hX v

/-- A register of at most q observed sites needs q+1+l layers to
attain trace-norm error at most 2⁻ˡ. The support count is independent
of the number of sites and the number of ordered sweeps. -/
theorem window {q : ℕ} (hn : 0 < n) (hk : 0 < k) (hr : 0 < r)
    (ht : 192*k*r*|β| ≤ 1) (hF : Incidence F r) (hL : L ≤ n*m)
    (hf : ∀ i, (F i).card ≤ k) (hd : ∀ i, Diameter p (F i) w)
    (hs : ∀ i, Supported (F i) (H i)) (hH : ∀ i, ‖H i‖ ≤ 1)
    (hψ : ‖ψ‖ = 1) (hp : ProductClustering.Product ψ)
    (hq : S.card ≤ q) (l : ℕ) :
    let T := block p S (q+1+l) w
    S ⊆ T ∧ T.card ≤ q*(2*((q+1+l)*w)+1)^d ∧
      traceDist (marginal S (trotterSeq H (β/n) ψ L))
        (marginal S (trotterSeq (restrict F T H) (β/n) ψ L)) ≤ 1/2^l := by
  intro T
  refine ⟨subset_neighborhood p S (Nat.cast_nonneg _),
    (volume p S _ _).trans (Nat.mul_le_mul_right _ hq),?_⟩
  refine (trace_error hn hk hr ht hF hL hf hd hs hH hψ hp S (q+1+l)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),pow_add,pow_succ,one_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hq) (by norm_num)

end Qatlib.Papers.QImagTime19.MainResults.FilterWindow
