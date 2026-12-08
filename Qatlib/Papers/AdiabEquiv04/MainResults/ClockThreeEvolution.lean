/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeCompression
public import Qatlib.Papers.AdiabEquiv04.MainResults.PhysicalClockTime
public import Qatlib.Papers.AdiabEquiv04.MainResults.Model.EigenRayleigh

@[expose] public section

/-!
# Physical-time dynamics of the penalized three-local path

The Schrödinger equation in [AharonovEtAl2007Adiabatic], §2.1 and
Theorem 3.15, printed pp. 7 and 20, evolves the initial history vector
under the physical Hamiltonian at interpolation parameter t/T.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- The final state of the actual penalized three-local path in physical time. -/
def sourceThreeEvolution (n L : ℕ) (hL : 2 ≤ L) (gates : GateSeq n) (J T : ℝ) :
    Vector (TotalBasis n L) :=
  orderedEvolution (fun t => (-Complex.I) • (sourcePathThree n L hL gates J (t / T)).mat) 0 T *ᵥ
    zeroTotal n L

/-- The matrix of the three-local path is continuous in the interpolation parameter. -/
theorem source_three_path_continuous {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n) (J : ℝ) :
    Continuous (fun u => (sourcePathThree n L hL gates J u).mat) := by
  change Continuous (fun u : ℝ => (↑(1 - u) : ℂ) • (Hinit3 n L hL J).mat +
    (u : ℂ) • (sourceFinalThree n L hL gates J).mat)
  fun_prop

/-- The actual three-local evolution is unitary and sends the initial history state
to a normalized final state. -/
theorem source_three_evolution_normalized {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (J T : ℝ) : IsNormalized (sourceThreeEvolution n L hL gates J T) := by
  let K := fun t => -((sourcePathThree n L hL gates J (t / T)).mat)
  have hK : Continuous K := ((source_three_path_continuous hL gates J).comp (by fun_prop)).neg
  have hH (t : ℝ) : (K t).IsHermitian := (sourcePathThree n L hL gates J (t / T)).herm.neg
  have hUnit :
      orderedEvolution (fun t => (-Complex.I) • (sourcePathThree n L hL gates J (t / T)).mat) 0 T ∈
        unitaryGroup (TotalBasis n L) ℂ := by
    simpa only [K, smul_neg, neg_smul] using
      ordered_evolution_hermitian_unitary (TotalBasis n L) K hK hH 0 T
  exact (normSq_isometry _ (Matrix.mem_unitaryGroup_iff'.mp hUnit) _).trans (normSq_zeroTotal n L)

/-- Rescaling the three-local path to the unit interval keeps exactly the
same output vector, with the sign of the source equation. -/
theorem source_three_sweep_eq {n L : ℕ} (hL : 2 ≤ L) (gates : GateSeq n)
    (J T : ℝ) (hT : T ≠ 0) :
    orderedEvolution (fun u => (-(Complex.I * (T : ℂ))) • (sourcePathThree n L hL gates J u).mat)
      0 1 *ᵥ zeroTotal n L = sourceThreeEvolution n L hL gates J T := by
  rw [sourceThreeEvolution]
  rw [schrodinger_physical_time _ (source_three_path_continuous hL gates J) T hT]

end Qatlib.Papers.AdiabEquiv04.MainResults
