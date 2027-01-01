/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.ClusterReadout.Matrix
public import Qatlib.Papers.QImagTime19.MainResults.ClusterReadout.Scalar

@[expose] public section

/-!
# A uniform trace-norm guarantee from connected supports at every prefix
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.ClusterReadout

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterDeletion (Weak)
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op mean overlap)
open Qatlib.Papers.QImagTime19.MainResults.FilterWord
  (supports updates perturb order path keep not_update)
open Qatlib.Papers.QImagTime19.MainResults.FilterWindow (terms path_eq)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction (schedule)
open Qatlib.Papers.QImagTime19.MainResults.LayerColoring (Incidence)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.SupportResponse (select profile)
open Qatlib.Papers.QImagTime19.MainResults.SupportSearch (clusters touching links)
open Qatlib.Papers.QImagTime19.MainResults.SupportSeries (coeff)

variable {N m n k r q l L : ℕ} {S T : Finset (Fin N)}
  {F : Fin m → Finset (Fin N)} {B : Finset (Fin m)}
  {A : Op N} {ψ : State (Bits N)} {τ β : ℝ} {H : Fin m → Op N}

variable [NeZero m]

/-- The whole reduced matrix is controlled in trace norm, with no
dimension factor, using the same family of supports for all tests. -/
theorem trace_error (hn : 0 < n) (hk : 0 < k) (hr : 0 < r)
    (ht : 192*k*r*|β| ≤ 1) (hF : Incidence F r) (hL : L ≤ n*m)
    (hf : ∀ i, (F i).card ≤ k) (hs : ∀ i, Supported (F i) (H i))
    (hH : ∀ i, ‖H i‖ ≤ 1) (hψ : ‖ψ‖ = 1) (hp : ProductClustering.Product ψ)
    (hq : S.card ≤ q) (l : ℕ) :
    traceDist (estimate S H (β/n) ψ L (clusters F S q k r l))
      (marginal S (trotterSeq H (β/n) ψ L)) ≤ 1 / 2^l := by
  let R := clusters F S q k r l
  let ρ := estimate S H (β/n) ψ L R
  let σ := marginal S (trotterSeq H (β/n) ψ L)
  have hh : (ρ - σ).IsHermitian :=
    (estimate_hermitian S H (β/n) ψ L R).sub (hermitian _ _)
  obtain ⟨X,_,_,hx,hv⟩ := OutsideTest.witness
    ((splitSites S).trans (Equiv.prodComm _ _)) hh
  change MainResults.traceNorm (ρ - σ) ≤ _
  rw [←hv]
  refine (Complex.re_le_norm _).trans ?_
  unfold ρ σ R
  rw [Matrix.mul_sub,Matrix.trace_sub,estimate_test,expectation,norm_sub_rev]
  exact scalar hn hk hr ht hF hL hf hs hH hψ hp (S:=S) (A:=lift (splitSites S) X)
    ⟨X,rfl⟩ hx hq l

end Qatlib.Papers.QImagTime19.MainResults.ClusterReadout
