/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime.Transport

@[expose] public section

/-!
# Time transport for zero-jump semigroups
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler

variable {D m : ℕ} {S : Spec D m} {X Y P : Operator D} {a b r : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.SpinPauli (Printed)
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)

variable {q n : ℕ} {t c : ℝ}

private theorem iterate {F G : Module.End ℂ (Operator D)}
    (h : ∀ X, (t:ℂ) • G X = F X) (X : Operator D) (i : ℕ) :
    (t:ℂ)^i • (G^[i]) X = (F^[i]) X := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ,
      mul_smul,h,←map_smul,ih]

/-- Dividing the Hamiltonian by t and running for t gives exactly the
same map as the original zero-jump generator run for one time unit. -/
theorem transport (L : Lists D m q) (hj : ∀ i, L.spec.jump i = 0) (ht : 0 < t) :
    (rescale L t⁻¹).spec.flow t ht.le = L.spec.flow 1 zero_le_one := by
  apply LinearMap.ext
  intro X
  change lindbladSemigroup (rescale L t⁻¹).spec.model t X =
    lindbladSemigroup L.spec.model 1 X
  rw [lindbladSemigroup,lindbladSemigroup]
  refine tsum_congr fun i => ?_
  have he := iterate (generator L hj ht) X i
  change ((t:ℂ)^i / i.factorial) • ((rescale L t⁻¹).spec.generator^[i]) X =
    ((↑(1:ℝ):ℂ)^i / i.factorial) • (L.spec.generator^[i]) X
  rw [Complex.ofReal_one,one_pow,←he,smul_smul]
  congr 1
  ring

open Qatlib.Concepts.BlockEncoding.EncodingCore

theorem energy_mass (L : Lists D m q) (ht : 0 < t) :
    t * (rescale L t⁻¹).h = L.h := by
  simp only [Lists.h,rescale,multiply,coefficientMass,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),Finset.mul_sum,←mul_assoc,
    mul_inv_cancel₀ ht.ne',one_mul]

/-- Every large Hamiltonian coefficient forces a large normalized
time even after rescaling the input to a different physical time. -/
theorem normalized (L : Lists D m q) (ht : 0 < t)
    (i : Fin q) : ‖L.energy.coeff i‖ ≤ t*(rescale L t⁻¹).scale := by
  have hi : ‖L.energy.coeff i‖ ≤ L.h :=
    Finset.single_le_sum (f:=fun j => ‖L.energy.coeff j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  rw [Lists.scale,mul_add,energy_mass L ht]
  exact hi.trans (le_add_of_nonneg_right (mul_nonneg ht.le (Lists.v_nonneg _)))

end Qatlib.Papers.LindbladSim16.MainResults.PhysicalTime
