/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# All three measured first derivatives along the fixed trajectory
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Channels

open Filter Set
open scoped Topology ContDiff
open DomainFlow Wall
variable {δ x y t C L ε M : ℝ} {j k m n p r : ℕ} {a b : Ambient}
variable {U V : ℕ → ℝ → Gate Ambient} {u v z w : Space}
variable {A B : (n : ℕ) → Operator (Test (width n))}
variable {G H : ℝ → Gate Space} {X Y : Module.End ℂ Domain}

open DomainFlow.Gauge (Packet evolve diff)

/-- The affine transport formula on one packet, with every
quantity measured on the common operator domain. -/
theorem transport (i : Fin 3) (w : Test δ) (s : ℝ) :
    (basis δ i (orbit w s)).val =
      evolve id contDiff_id s ((basis δ i w).val + ((shift i s:ℂ)*Complex.I) • w.val) := by
  fin_cases i
  · exact gradient w s
  · change (fieldOp δ (orbit w s)).val - diff (orbit w s).val =
      evolve id contDiff_id s ((fieldOp δ w).val - diff w.val + (((-s:ℝ):ℂ)*Complex.I) • w.val)
    rw [field_motion,gradient,← map_sub,Complex.ofReal_neg,neg_mul,neg_smul]
    congr 1
    abel
  change Complex.I • evolve id contDiff_id s w.val =
    evolve id contDiff_id s (Complex.I • w.val + (((0:ℝ):ℂ)*Complex.I) • w.val)
  rw [Complex.ofReal_zero,zero_mul,zero_smul,add_zero,map_smul]

/-- The same transport identity after moving both sides
to the ambient packet completion. -/
theorem transport_ambient (i : Fin 3) (w : Test δ) (s : ℝ) :
    includeTest δ (basis δ i (orbit w s)) =
      target s (includeTest δ (basis δ i w) + ((shift i s:ℂ)*Complex.I) • includeTest δ w) := by
  change ((basis δ i (orbit w s)).val : Ambient) =
    target s (((basis δ i w).val : Ambient) + ((shift i s:ℂ)*Complex.I) • (w.val : Ambient))
  rw [← UniformSpace.Completion.coe_smul,← UniformSpace.Completion.coe_add,
    target,extend_coe,transport]

/-- Projection of the full velocity formula on the superposition. -/
theorem response_eval (i : Fin 3) (s : ℝ) (n : ℕ) :
    response i s n = (amplitude n:ℂ) • includeTest (width n)
      (basis (width n) i (orbit (initial (pos n) (small n)) s)) := by
  change target s (derivativeState i n + ((shift i s:ℂ)*Complex.I) • mixture n) = _
  rw [mixture_eval,derivative_eval,smul_comm ((shift i s:ℂ)*Complex.I),← smul_add,map_smul,
    transport_ambient]
  rfl

/-- Every actual first generator domain contains the entire
target trajectory of this single initial state. -/
theorem mixture_moves (i : Fin 3) (s : ℝ) :
    Moves (physical i) (evolution s mixture) (response i s) := by
  apply (moves_iff (fun n => basis_realized (pos n) i)).mpr
  intro n
  rw [response_eval,evolution,action_eval,mixture_eval,map_smul,peakState,inputState,target_test]
  let u := orbit (initial (pos n) (small n)) s
  have h := (basis_realized (pos n) i).2.2.2 u
  unfold Velocity
  simp only [map_smul]
  exact h.const_smul (amplitude n:ℂ)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
