/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.WindowData.Coordinates

@[expose] public section

/-!
# A local quadratic readout from the initial single-qubit amplitudes
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.WindowData

open Matrix Finset LocalSupport LocalFilter LatticeSupport
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.FilterSupport (Op)
open Qatlib.Papers.QImagTime19.MainResults.CutContraction
  (Filters endpoint endpoint_zero endpoint_succ pairSum pairSum_eq
   embedded filterTable embedded_filter sequence normalized_readout tensor_unit)
open Qatlib.Papers.QImagTime19.MainResults.LatticeEvolution (index)
open Qatlib.Papers.QImagTime19.MainResults.FinalSupport (tensor tensor_amp)
open Qatlib.Papers.QImagTime19.MainResults.Resource.PauliTable
  (Label test moments on_state)

variable {N d m n k r w L v : ℕ} {S T : Finset (Fin N)}
    {F : Fin m → Finset (Fin N)} {a : Fin N → State Bool} {τ β : ℝ}
    {p : Fin N ↪ (Fin d → ℤ)}

/-- The product amplitudes restricted to the chosen window. -/
def seed (T : Finset (Fin N)) (a : Fin N → State Bool) (x : Space T) :=
  ∏ i : T, amp (a i.val) (x i)

/-- This outside factor is used only to verify cancellation. The
algorithm never tabulates an outside bit string. -/
def rest (T : Finset (Fin N)) (a : Fin N → State Bool) (x : {i // i ∉ T} → Bool) :=
  ∏ i : {i // i ∉ T}, amp (a i.val) (x i)

theorem split_seed (T : Finset (Fin N)) (a : Fin N → State Bool)
    (x : {i // i ∉ T} → Bool) (y : Space T) :
    amp (tensor a) ((splitSites T).symm (x,y)) = rest T a x * seed T a y := by
  let z := (splitSites T).symm (x,y)
  have he : splitSites T z = (x,y) := (splitSites T).apply_symm_apply _
  have hx (i : {j // j ∉ T}) : z i.val = x i :=
    congrFun (congrArg Prod.fst he) i
  have hy (i : T) : z i.val = y i :=
    congrFun (congrArg Prod.snd he) i
  change amp (tensor a) z = _
  rw [tensor_amp,←Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ T),mul_comm]
  simp only [hx,hy,rest,seed]
  congr 3
  exact Subsingleton.elim _ _

variable [NeZero m]

/-- It suffices to evaluate two quadratic forms on the reduced list
of coordinates, with the original filter order and an identity test
in the denominator. This is valid for each prefix independently. -/
theorem value (ha : ∀ i, ‖a i‖ = 1) (A : Filters F) (τ : ℝ) (L : ℕ) (h : S ⊆ T)
    (M : Matrix (Space S) (Space S) ℂ) :
    let U := transitions T (filterTable A τ)
    let Z := pairSum U (seed T a) L 1
    Z ≠ 0 ∧ pairSum U (seed T a) L (place h M) / Z =
      FilterSupport.mean (trotterSeq (FilterWindow.restrict F T (embedded A)) τ (tensor a) L)
        (lift (splitSites S) M) := by
  have hn := normalized_readout (FilterWindow.restrict F T (embedded A)) τ
    (tensor_unit ha) L (lift (splitSites S) M)
  have hv := local_ratio (sequence_eq T A τ) (split_seed T a) L (place h M) hn.1
  rw [place_eq] at hv
  exact ⟨hv.1,hv.2.trans hn.2⟩

/-- In particular, using a local Pauli test recovers the exact moment
of the truncated physical trajectory. -/
theorem moment (ha : ∀ i, ‖a i‖ = 1) (A : Filters F) (τ : ℝ) (L : ℕ) (h : S ⊆ T)
    (u : Label S) :
    let U := transitions T (filterTable A τ)
    pairSum U (seed T a) L (place h (test S u)) / pairSum U (seed T a) L 1 =
      moments S (marginal S (trotterSeq (FilterWindow.restrict F T (embedded A))
        τ (tensor a) L)) u := by
  rw [on_state]
  exact (value ha A τ L h (test S u)).2

end Qatlib.Papers.QImagTime19.MainResults.WindowData
