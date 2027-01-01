/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.BushPacket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transfer of physical Rayleigh energies with the first correction retained

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Real Finset Filter Critical BushGap Oscillator Hermite
open scoped Topology
variable {n i j k l m p : ℕ} {s a b c h u v x y z α β d r e ε δ σ τ : ℝ}
variable {f g F G : ℕ → ℝ} {q : Bool} {E L μ T K R : ℝ}

namespace Correction

variable {X Y Z S A B : ℕ → ℝ} {I J : ℕ → ℕ} {H G₁ G₂ : ℕ → ℕ → ℝ}
variable {C M : ℝ} {r₁ r₂ : ℕ}
variable {L₁ L₂ : ℕ → ℕ} {U V W Y₁ Y₂ Z₁ Z₂ : ℕ → ℕ → ℝ}
variable {F₁ F₂ : ℕ → ℕ → ℝ × ℝ}

/-- Mesh error in the inner potential written using the long index. -/
theorem weight_gap (hs : NearTime S) :
    Spread 2 (fun n i => Oscillator.weight n (S n) reserveAt i-fullWeight S n (anchor n+i)) := by
  refine hs.field_compare.congr ?_
  exact Eventually.of_forall fun _ _ _ => by rw [fullWeight,coord,aligned];ring

/-- The analogous stiffness difference includes the physical mesh normalization. -/
theorem stiffness_gap (hs : NearTime S) :
    Spread 2 (fun n i => tension n (S n) i-fullFactor n (anchor n+i)*alignedEdge n i) := by
  refine hs.edge_compare.congr ?_
  exact Eventually.of_forall fun _ _ _ => by rw [fullFactor,coord,aligned];ring

/-- Exact summation of the two pointwise error arrays after matching the grids. -/
theorem packet_gap (S : ℕ → ℝ) (n : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ range (n+1), (Oscillator.weight n (S n) reserveAt i-
      fullWeight S n (anchor n+i))*inside n g i^2) +
    (∑ i ∈ range n, (tension n (S n) i-fullFactor n (anchor n+i)*alignedEdge n i)*
      slopeAt n (inside n g) i^2) =
        scalarCost n (S n) (inside n g)-innerPacket S n g := by
  rw [scalarCost,innerPacket,add_sub_add_comm,weighted,motion,← sum_sub_distrib,
    ← sum_sub_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)
  · rw [sub_mul]
    rfl
  rw [sub_mul,slopeAt_cost,mul_assoc,edge_match]
  rfl

/-- Uniformly weighted moments turn the coefficientwise expansion into
an order-two estimate on the actual sequence of Rayleigh quotients. -/
theorem SmoothSpin.comparison (h : SmoothSpin long V) (hs : NearTime S) :
    Rate 2 (fun n => scalarCost n (S n) (restrictSpin V n)-packet S n (V n)) := by
  have hw := h.short.mass.vertices (weight_gap hs)
  have ht := h.short.edges.edges (stiffness_gap hs)
  refine ((hw.add ht).sub (h.remove hs 2)).congr ?_
  filter_upwards with n
  unfold restrictSpin
  rw [packet_gap]
  ring

/-- Lower side of the spectral comparison for an arbitrary normalized
physical low direction, using its actual moving root projection. -/
theorem Low.packet (h : Low q S F₁) (hs : Centered S) :
    Under (fun n => Correction.packet S n (pushSpin (projected S F₁) n)) (levelAt q S) := by
  have hv := (h.smooth hs).extend.comparison hs.near
  have ht : Rate 2 (fun n => scalarCost n (S n) (projected S F₁ n)-
      Correction.packet S n (pushSpin (projected S F₁) n)) := by
    exact hv.congr (Eventually.of_forall fun _ => by rw [restrictSpin,pushSpin,inside_energy])
  exact (under_right ht).trans (h.compare hs)

end Correction

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
