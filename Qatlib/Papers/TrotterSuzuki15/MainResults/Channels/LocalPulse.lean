/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Channels.Buffered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Short symmetric steps of the original wrapped generators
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
open SourceTermCount
open DomainFlow.Gauge
variable {f g : Packet}

/-- On an entire buffered packet the physical gauge gate
agrees with the smooth quadratic phase. -/
theorem buffered_wrap (hd : 0 < δ) (hb : δ ≤ 1) (h : Buffered δ f) :
    wrap hd (f:Ambient) = (phase bowl smooth_bowl f : Ambient) := by
  let w : Test δ := ⟨f,buffered_mem hd hb h⟩
  change wrap hd (w.val:Ambient) = (phase bowl smooth_bowl w.val : Ambient)
  rw [wrap_test]
  congr 1
  apply Packet.ext
  intro x
  rw [twist_eval,phase_eval]
  by_cases hx : w.val x = 0
  · rw [hx,mul_zero,mul_zero]
  rw [phasor,ramp,one_mul,saw_on_support hd hb h (show f x ≠ 0 from hx)]
  rfl

/-- The inverse wrapped gate also agrees with the smooth
inverse on every buffered packet. -/
theorem buffered_unwrap (hd : 0 < δ) (hb : δ ≤ 1) (h : Buffered δ f) :
    (wrap hd).symm (f:Ambient) = ((phase bowl smooth_bowl).symm f : Ambient) := by
  have h' : Buffered δ ((phase bowl smooth_bowl).symm f) := by
    intro x hx
    rw [phase_inverse,phase_eval] at hx
    exact h _ (right_ne_zero_of_mul hx)
  apply (wrap hd).injective
  rw [LinearIsometryEquiv.apply_symm_apply,buffered_wrap hd hb h',
    LinearIsometryEquiv.apply_symm_apply]

/-- The two visits to the physical gauge occur half a step
on either side of the localized packet. -/
theorem two_visits (hd : 0 < δ) (h : Localized δ f) (ht : |t| ≤ δ/8) :
    Buffered δ (translation (t/2) f) ∧
    Buffered δ (translation (-t) ((phase bowl smooth_bowl).symm (translation (t/2) f))) := by
  constructor
  · refine buffered_shift hd h (t := t/2) ?_ (fun _ hx => hx)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  refine buffered_shift hd h (t := -(t/2)) ?_ (fun x hx => ?_)
  · rw [abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  rw [translation_eval,phase_inverse,phase_eval,translation_eval,
    show x + -t + t/2 = x + -(t/2) by ring] at hx
  exact right_ne_zero_of_mul hx

/-- The original wrapped physical gates implement the exact
target on each localized packet for sufficiently short steps,
including negative ones. -/
theorem local_exact (hd : 0 < δ) (hb : δ ≤ 1) (h : Localized δ f)
    (ht : |t| ≤ δ/8) :
    right (t/2) (left hd t (right (t/2) (f:Ambient))) = target t (f:Ambient) := by
  obtain ⟨ha,hb'⟩ := two_visits hd h ht
  rw [left_apply,right,right,extend_coe,buffered_unwrap hd hb ha,extend_coe,
    buffered_wrap hd hb hb',extend_coe,target,extend_coe]
  exact congrArg (fun v : Packet => (v : Ambient)) (packet_exact f t)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Channels
