/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.AdiabaticEvol00.MainResults.AdiabaticDefs
public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.TimeOrdered.TimeOrderedConsumers

/-!
# Freezing the linear adiabatic interpolation

[FarhiEtAl2000], §5, Eqs. (5.3)–(5.6), freezes a time-dependent Hamiltonian at
the left endpoint of each uniform slice. For the affine path the speed is bounded
by the norm of the endpoint difference divided by the physical running time.
The resulting estimate counts whole frozen evolutions. The local gate expansion
of each frozen evolution is the subsequent step in Eq. (5.7).
-/

public section

namespace Qatlib.Papers.AdiabaticEvol00.MainResults

open Qatlib.Papers.AdiabaticEvol00.MainResults
open Qatlib.Concepts.LchsSimulation.TimeOrdered
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped Matrix.Norms.L2Operator

/-- The left-endpoint word on M slices of the physical interpolation is unitary,
uses M frozen evolutions, and incurs state error at most T‖HP−HB‖/(2M) on unit
inputs. The bound below includes the input norm for arbitrary vectors. -/
theorem frozen_slice_word_error {D M : ℕ} (HB HP : Operator D)
    (hB : HB.IsHermitian) (hP : HP.IsHermitian) {T : ℝ} (hT : 0 < T) (hM : 0 < M) :
    let H := fun t : ℝ => interpolate HB HP (t / T)
    let word := sampledEvolutionWord H T M
    IsUnitaryCircuit word ∧ GateCount word = M ∧
      ∀ ψ : QState (Fin D), ‖toEuclidean_fromVec (Run 1 word ψ -
        (orderedEvolution (fun t => Complex.I • H t) 0 T).mulVec ψ)‖ ≤
          T * ‖HP - HB‖ / (2 * M) * ‖toEuclidean_fromVec ψ‖ := by
  let H := fun t : ℝ => interpolate HB HP (t / T)
  have hc : Continuous H := (continuous_interpolate HB HP).comp (continuous_id.div_const T)
  have hLip (u v : ℝ) : ‖H u - H v‖ ≤ (‖HP - HB‖ / T) * |u - v| := by
    have hdiff : H u - H v = ((u - v) / T) • (HP - HB) := by
      dsimp [H, interpolate]
      simp only [sub_div]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hT]
    exact le_of_eq (by ring)
  obtain ⟨hu, _, hg, he⟩ := ordered_sampled_program_error_and_cost (Fin D) H T
    (‖HP - HB‖ / T) M hc (fun t => interpolate_isHermitian HB HP hB hP (t / T)) hT.le
    (by positivity) hM (fun u _ v _ => hLip u v)
  refine ⟨hu, hg, fun ψ => ?_⟩
  have hscale : ‖HP - HB‖ / T * T ^ 2 / (2 * M) = T * ‖HP - HB‖ / (2 * M) := by
    field_simp [hT.ne']
  simpa only [hscale] using he ψ

end Qatlib.Papers.AdiabaticEvol00.MainResults
