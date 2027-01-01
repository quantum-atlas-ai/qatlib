/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Arbitrarily scaled closing directions with a fixed active pair
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie

open Qatlib.Concepts.TrotterFormula GeneralOrder ConjugationWordRemainders
open SuzukiFourth RecursiveSuzuki LieStrang Trajectory
open DomainFlow Coupled Symplectic Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology


namespace PolynomialGauge
open DomainFlow.Gauge Polynomial
open scoped ContDiff
open UniformSpace (Completion)

/-- The translation and d+1 further directions form a finite
basis, with the opposite pulse in the zero slot. -/
abbrev Index (d : ℕ) := Option (Fin (d+1))

/-- Keep the two physical generators fixed and rescale just
the remaining polynomial directions to control the row maximum. -/
def family (d : ℕ) (B : ℝ) : Index d → Operator Packet
  | none => drift.gen
  | some i => (B⁻¹)^i.val • direction d i.val - if i = 0 then drift.gen else 0

/-- The second active generator is independent of B. -/
theorem second (d : ℕ) (B : ℝ) :
    family d B (some 0) = (backward (d+1)).gen := by
  rw [family,ite_eq_left rfl,Fin.val_zero,pow_zero,one_smul,back_eq]

/-- The supplementary directions are scaled monomial generators. -/
theorem extra (d : ℕ) (B : ℝ) (i : Fin (d+1)) (hi : i ≠ 0) :
    family d B (some i) = (B⁻¹)^i.val • direction d i.val := by
  rw [family,ite_eq_right hi,sub_zero]

/-- Every family member generates an actual invariant unitary
group with the prescribed strong derivative. -/
theorem groups (d : ℕ) (B : ℝ) (i : Index d) : ∃ g : Flow Packet, g.gen = family d B i := by
  rcases i with _|i
  · exact ⟨drift,rfl⟩
  by_cases hi : i = 0
  · subst i
    exact ⟨backward _,(second _ _).symm⟩
  rw [extra d B i hi]
  exact ⟨(multiplier (derivative^[i.val+1] (power (d+1)))).scale ((B⁻¹)^i.val),rfl⟩

/-- Linear independence of the entire real Lie basis. Bracketing
with the sum eliminates every multiplication term and recovers
the coefficient of the remaining translation. -/
theorem independent {d : ℕ} (hd : 0 < d) {B : ℝ} (hb : 0 < B) :
    LinearIndependent ℝ (family d B) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let m := fun j : Fin (d+1) => c (some j) * (B⁻¹)^j.val
  have he : (c none - c (some 0)) • drift.gen +
      (∑ j, m j • direction d j.val) = 0 := by
    have hs : ∑ j : Fin (d+1), c (some j) • (if j = 0 then drift.gen else 0) =
        c (some 0) • drift.gen := by simp [smul_ite]
    rw [Fintype.sum_option] at h
    simp only [family,smul_sub,← mul_smul,Finset.sum_sub_distrib,hs] at h
    rw [sub_smul,sub_add_eq_add_sub]
    exact (add_sub_assoc _ _ _).trans h
  have ha := congrArg (ad (direction d 0)) he
  simp only [map_add,map_sum,map_smul,commute,smul_zero,Finset.sum_const_zero,
    add_zero,map_zero] at ha
  rw [reverse_ad,advance] at ha
  have hc := (smul_eq_zero.mp ha).resolve_right (neg_ne_zero.mpr (first_nonzero hd))
  rw [hc,zero_smul,zero_add] at he
  have hz (j : Fin (d+1)) : c (some j) = 0 := by
    have he' := (Fintype.linearIndependent_iff.mp (independent_chain d)) m he j
    exact (mul_eq_zero.mp he').resolve_right (pow_ne_zero _ (inv_ne_zero hb.ne'))
  rcases i with _|j
  · exact (sub_eq_zero.mp hc).trans (hz 0)
  exact hz j

end PolynomialGauge

end Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteLie
