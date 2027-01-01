/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.TaylorObjective.Transfer
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The original physical step from approximate filters, readouts and optimization
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.TaylorObjective

open Matrix Finset LocalSupport LocalFilter FilterScale LatticeSupport
open scoped Matrix.Norms.L2Operator ComplexOrder
open Qatlib.Papers.QImagTime19.MainResults
open Qatlib.Papers.QImagTime19.MainResults.PulseTolerance (Near)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {M K ρ σ X Y : Matrix I I ℂ} {U : Matrix.unitaryGroup I ℂ} {δ : ℝ} {l : ℕ}

open Qatlib.Papers.QImagTime19.MainResults.CorrelationStep (Clustering)
open Qatlib.Papers.QImagTime19.MainResults.LocalSolver (localTerm)
open Qatlib.Papers.QImagTime19.MainResults.WindowData (Space)

variable {N d : ℕ} {p : Fin N ↪ (Fin d → ℤ)} {ψ : State (Bits N)}
    {S : Finset (Fin N)} {H : Matrix (Bits N) (Bits N) ℂ} {τ C v : ℝ}

theorem certified (hψ : ‖ψ‖ = 1) (hc : Clustering p C ψ)
    (hs : Supported S H) (hH : ‖H‖ ≤ 1) (ht : |τ| ≤ 1/2) (hv : 0 ≤ v)
    {ρ K : Matrix (Space (neighborhood p S v)) (Space (neighborhood p S v)) ℂ}
    (hρ : traceDist ρ (marginal (neighborhood p S v) ψ) ≤ 2 / 2^(l+5))
    (hK : ‖filterOp (localTerm (neighborhood p S v) H) τ - K‖ ≤ 1 / 2^(l+5))
    {U : Matrix.unitaryGroup (Space (neighborhood p S v)) ℂ}
    (hu : (ρ*Kᴴ).traceNorm ≤ 4 → Near (ρ*Kᴴ) U (1 / 2^(l+5))) :
    ‖imaginaryStep H τ ψ - act (lift (splitSites (neighborhood p S v)) U.val) ψ‖ ≤
      2 * Real.sqrt 2 * Real.exp (-v / (2*C)) + 2 * Real.sqrt (Real.exp 1 * (1 / 2^l)) := by
  let T := neighborhood p S v
  have he : ‖localTerm T H‖ ≤ 1 :=
    (LocalSolver.block_norm (splitSites T) (fun _ => false) H).trans hH
  have hh : Real.exp (1/2) ≤ 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    norm_num at h
    exact h
  have hh' : (1:ℝ)/2^(l+5) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ one_le_two
  have hρ' := hρ.trans_eq (show (2:ℝ)/2^(l+5) = 2*(1/2^(l+5)) by rw [←mul_div_assoc,mul_one])
  obtain ⟨hx,hy⟩ := bound (true_norm T hψ) ((filter_norm he ht).trans hh) hρ' hK hh'
  refine PulseTolerance.certified (l:=l) hψ hc hs hH ht hv
    (ρ:=marginal T ψ) (U:=U) ?_ (fun _ => transfer hx hy hu)
  unfold T
  rw [traceDist,RegisterAlignment.same_norm,sub_self,Matrix.traceNorm_zero]
  positivity

end Qatlib.Papers.QImagTime19.MainResults.TaylorObjective
