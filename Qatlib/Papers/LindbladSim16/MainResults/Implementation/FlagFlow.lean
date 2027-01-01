/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.FlagGenerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# No population transfer to the auxiliary flag at any time

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
variable {D d m q : ℕ} {A B : Operator D} {u t ε : ℝ}
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore

namespace Padding

/-- The time rescaling cancels exactly at every order of the exponential. -/
theorem coefficient (S : Spec D m) (hu : 0 < u) (X : Operator D) (t : ℝ) (k : ℕ) :
    (((t/u : ℝ) : ℂ)^k / k.factorial) • ((raised S u).generator^[k]) (sector 0 X) =
      includeMap 0 D (((t : ℂ)^k / k.factorial) • (S.generator^[k]) X) := by
  rw [iterate S hu.le,sector_smul,smul_smul]
  have he : (((t/u : ℝ) : ℂ)^k / k.factorial) * (u : ℂ)^k = (t : ℂ)^k / k.factorial := by
    rw [div_mul_eq_mul_div,←mul_pow,Complex.ofReal_div,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hu.ne')]
  rw [he]
  rfl

/-- The padded evolution agrees with the original one on every input matrix.
No positivity, Hermiticity or trace condition is imposed on that input. -/
theorem evolution (S : Spec D m) (hu : 0 < u) (ht : 0 ≤ t) (X : Operator D) :
    (raised S u).flow (t/u) (div_nonneg ht hu.le) (sector 0 X) = sector 0 (S.flow t ht X) := by
  let V := (includeMap 0 D).toContinuousLinearMap
  have h := V.hasSum (lindbladSemigroup_hasSum S.model t X)
  apply (lindbladSemigroup_hasSum (raised S u).model (t/u) (sector 0 X)).unique
  exact h.congr_fun (fun k => coefficient S hu X t k)

/-- Reading the physical block after the enlarged evolution returns the original channel. -/
theorem recover (S : Spec D m) (hu : 0 < u) (ht : 0 ≤ t) (X : Operator D) :
    (leg D 0)ᴴ * (raised S u).flow (t/u) (div_nonneg ht hu.le) (sector 0 X) * leg D 0 =
      S.flow t ht X := by
  rw [evolution S hu,extract]

end Padding

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
