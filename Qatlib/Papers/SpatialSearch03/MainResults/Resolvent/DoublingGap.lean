/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.GridRefinement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# An exact dyadic increment of the first spectral moment

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open scoped Classical

/-- Fine-grid dispersion scaled with the coarse side length. -/
def fineEnergy (n : ℕ) (m : Frequency d) (p : HalfPair d) :=
  scaledEnergy (2*n) (fineIndex m p) / 4

/-- Pairing both displacements removes the linear, non-summable term. -/
def pairedGap (n : ℕ) (m : Frequency d) (p : HalfPair d) :=
  ((fineEnergy n m p)⁻¹ + (fineEnergy n m p.swap)⁻¹)/2 - (scaledEnergy n m)⁻¹

/-- Sum of paired differences on the centered cube. -/
def gridGap (n : ℕ) (m : Frequency d) : ℝ :=
  if inZone n m then ∑ p : HalfPair d, pairedGap n m p else 0

theorem pairedGap_sum (n : ℕ) (m : Frequency d) :
    ∑ p : HalfPair d, pairedGap n m p =
      (∑ p : HalfPair d, (fineEnergy n m p)⁻¹) -
        (2:ℝ)^d * (2:ℝ)^d * (scaledEnergy n m)⁻¹ := by
  have h : ∑ p : HalfPair d, (fineEnergy n m p.swap)⁻¹ =
      ∑ p : HalfPair d, (fineEnergy n m p)⁻¹ :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  rw [show (∑ p : HalfPair d, pairedGap n m p) =
    (∑ p : HalfPair d, (((fineEnergy n m p)⁻¹ +
      (fineEnergy n m p.swap)⁻¹)/2 - (scaledEnergy n m)⁻¹)) from rfl,
    sum_sub_distrib,← sum_div,sum_add_distrib,h,sum_const,nsmul_eq_mul]
  simp only [card_univ,HalfPair,HalfBits,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem mean_sum_all (n d : ℕ) [NeZero n] :
    ∑ v : V n d, (energy v)⁻¹ = (n:ℝ)^d * latSum1 n d := by
  rw [← mean_sum,rest,← add_sum_erase univ _ (mem_univ 0),energy_zero,_root_.inv_zero,zero_add]

theorem coarse_energy_sum (n d : ℕ) [NeZero n] :
    ∑ v : V n d, (scaledEnergy n (centredVec n v))⁻¹ =
      ((n:ℝ)^2)⁻¹ * ((n:ℝ)^d * latSum1 n d) := by
  simp_rw [scaledEnergy_centered,mul_inv,← mul_sum,mean_sum_all]

theorem fine_energy_sum (n d : ℕ) [NeZero n] :
    ∑ v : V n d, ∑ p : HalfPair d, (fineEnergy n (centredVec n v) p)⁻¹ =
      (2:ℝ)^d * (((n:ℝ)^2)⁻¹ * (((2*n:ℕ):ℝ)^d * latSum1 (2*n) d)) := by
  have he (v : V n d) (b t : HalfBits d) :
      (fineEnergy n (centredVec n v) (b,t))⁻¹ =
        ((n:ℝ)^2)⁻¹ * (energy (refineGrid n t (v,b)))⁻¹ := by
    rw [fineEnergy,scaledEnergy_reduce,← mul_inv]
    unfold refineGrid
    push_cast
    congr 1
    ring
  simp_rw [Fintype.sum_prod_type,he]
  calc
    _ = ∑ t : HalfBits d, ∑ v : V n d, ∑ b : HalfBits d,
        ((n:ℝ)^2)⁻¹ * (energy (refineGrid n t (v,b)))⁻¹ := by
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl;intro v _;rw [sum_comm]
    _ = _ := by
      have hu (t : HalfBits d) := sum_refineGrid n t
        (fun w => ((n:ℝ)^2)⁻¹ * (energy w)⁻¹)
      simp_rw [hu,← mul_sum,mean_sum_all]
      simp [HalfBits]
      ring

/-- In dimension three, one half-grid refinement extracts exactly n times
the first-moment increment, up to the number of bit pairs. -/
theorem gridGap_identity (n : ℕ) [NeZero n] :
    ∑' m : Frequency 3, gridGap n m =
      64 * ((n:ℝ) * (latSum1 (2*n) 3 - latSum1 n 3)) := by
  have hh : Function.support (gridGap n (d:=3)) ⊆ Set.range (centredVec (d:=3) n) := by
    intro m hm
    rw [← inZone_iff]
    by_contra h
    exact hm (by rw [gridGap,ite_eq_right h])
  rw [← (centredVec_injective n).tsum_eq hh,tsum_fintype]
  simp_rw [gridGap,ite_eq_left (inZone_centered _),pairedGap_sum]
  rw [sum_sub_distrib,← mul_sum,fine_energy_sum,coarse_energy_sum]
  have hn := NeZero.pos n
  push_cast
  field_simp
  ring

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
