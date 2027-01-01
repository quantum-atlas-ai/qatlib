/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.Signs.Symmetric
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The exact signed Max-2XOR mean of Section 3

The marked predicate is measured in full and the independent
predicate draw is averaged after the quantum measurement. The
formula keeps the two endpoint degrees separate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Signs

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open PredicateFour.FamilySupport Readout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (H : Fin m → Finset V)
variable (hm : 0 < m) (hn : ∀ i, (H i).Nonempty)
variable (i : Fin m) (β γ : ℝ)

/-- Extra clauses incident on v once the marked clause is removed. -/
def additional (i : Fin m) (v : V) :=
  ((Finset.univ.filter fun j => v ∈ H j).erase i).card

/-- The exact averaged improvement of the signed XOR clause. -/
def excessMean :=
  (xorFamily m hm H).instanceLaw.expect ((xorSelection H hm hn).increment β γ i)

/-- Constant removal yields precisely the signed contribution
computed by the marked-phase expansion. -/
theorem xor_excess :
    excessMean H hm hn i β γ =
      (signed H hm hn).contribution i ((signed H hm hn).amplitude i) γ (H i) β := by
  change (signed H hm hn).samples.expect ((xorSelection H hm hn).increment β γ i) = _
  unfold Drive.contribution
  congr 1
  funext ω
  let c := (signed H hm hn).cost ω
  change born c β γ (xorPredicate (H i) (sgn (ω i))).val -
      constraintMean (xorPredicate (H i) (sgn (ω i))) = _
  rw [constraintMean_xor (hn i),signed_amplitude]
  change (∑ z, law c β γ z * ((1 + sgn (ω i) * charFun (H i) z) / 2)) -
    1/2 = sgn (ω i) / 2 * ∑ z, law c β γ z * charFun (H i) z
  simp only [← mul_div_assoc,mul_add,mul_one,← Finset.sum_div,Finset.sum_add_distrib,total]
  rw [show (∑ z, law c β γ z * (sgn (ω i) * charFun (H i) z)) =
      sgn (ω i) * ∑ z, law c β γ z * charFun (H i) z by
    rw [Finset.mul_sum];exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _]
  ring

omit [Fintype V] [DecidableEq V] in
private theorem half_weight {S F : Finset V} (hs : S.card = 2) (hf : F.card = 1) :
    weight (Real.pi/8) S F = -Complex.I / 2 := by
  rw [weight,hs,hf,show (2:ℝ)*(Real.pi/8)=Real.pi/4 by ring,Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have hm : (Real.sqrt 2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]
  push_cast
  ring_nf
  rw [hm]
  ring

/-- Eq. (3.6) averaged over signs and evaluated at β = π/8. -/
theorem edge_mean {u v : V} (huv : u ≠ v) (h : H i = {u,v}) :
    excessMean H hm hn i (Real.pi/8) γ = Real.sin γ / 4 *
      (Real.cos γ ^ additional H i u + Real.cos γ ^ additional H i v) := by
  rw [xor_excess]
  apply Complex.ofReal_inj.mp
  rw [Drive.contribution_eq]
  let A := signed H hm hn
  let f (F : Finset V) := weight (Real.pi/8) (H i) F *
    A.branch i (A.amplitude i) γ (H i) F
  have hh : (H i).card = 2 := by simp [h,huv]
  have hz (F : Finset V) (hf : F ⊆ H i) (he : ¬Odd F.card) : f F = 0 := by
    unfold f A
    rw [xor_branch H hm hn i γ hf,ite_eq_right he,mul_zero]
  have hp (w : V) (hw : w ∈ H i) :
      f {w} = (Real.sin γ:ℂ) / 4 * (Real.cos γ:ℂ)^additional H i w := by
    have hc : (A.rest i {w}).card = additional H i w := by
      rw [Drive.rest,Drive.single]
      rfl
    unfold f A
    rw [xor_branch H hm hn i γ (Finset.singleton_subset_iff.mpr hw),
      half_weight hh (Finset.card_singleton _),ite_eq_left (by simp)]
    rw [show ((signed H hm hn).rest i {w}).card = _ from hc]
    ring_nf
    rw [Complex.I_sq]
    ring
  change ∑ F ∈ (H i).powerset, f F = _
  rw [h,Finset.sum_powerset_insert (show u ∉ ({v} : Finset V) by simpa using huv),
    show ({v} : Finset V) = insert v (∅ : Finset V) from rfl,
    Finset.sum_powerset_insert (Finset.notMem_empty _),
    Finset.sum_powerset_insert (Finset.notMem_empty _)]
  simp only [Finset.powerset_empty,Finset.sum_singleton,Finset.insert_empty]
  rw [hz ∅ (Finset.empty_subset _) (by simp),hp v (by simp [h]),hp u (by simp [h]),
    hz {u,v} (by rw [h]) (by rw [← h,hh];decide)]
  push_cast
  ring

end Qatlib.Papers.QAOACSP16.MainResults.Signs
