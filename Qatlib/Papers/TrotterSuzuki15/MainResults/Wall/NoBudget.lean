/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TrotterSuzuki15.MainResults.Wall.Growth
public import Qatlib.Papers.TrotterSuzuki15.MainResults.Trajectory.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common obstruction to the asymptotic and rounded finite Lie charges
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.TrotterSuzuki15.MainResults.Wall

open Filter Set
open scoped Topology ContDiff
open DomainFlow DomainFlow.Gauge MeasureTheory UniformSpace
variable {δ x y t C ε : ℝ} {n m : ℕ} {v f g : Packet}
open scoped Real
variable {u : Test δ} {a b : ℝ} {z : Ambient}
open SourceTermCount
variable {p r : ℕ} {s y M L : ℝ}

/-- A precise failed estimate on the specified ambient problem.
Both a proposed affine upper charge and the integer prescription
of (14) are tested on the same input and tolerance. -/
def Fails (hd : 0 < δ) (hb : δ ≤ 1) (n p : ℕ) (ε C L M : ℝ) :=
  let y := height (initial hd hb) n
  let r := sourceSegments p 2 (Trajectory.rowMax rows) y clock ε
  let b := peak (initial hd hb)
  0 < ε ∧ ε ≤ y*clock ∧ 0 < r ∧ M ≤ y ∧ M ≤ y*clock/ε ∧ M ≤ charge p y ε ∧
  Converges (2*p) (size p) r clock b ∧ Trajectory.budget (2*p) (size p) r clock b = 0 ∧
  ∀ xs : List (Gate Ambient), (∀ G ∈ xs, Factor hd G) →
    ((xs.length:ℝ) ≤ C*charge p y ε + L ∨ xs.length ≤ r*size p) →
    ∀ c : ℂ, ‖c‖ = 1 →
      ε < ‖c • target clock (inputState hd hb) - product xs (inputState hd hb)‖

/-- A single comparison with the inverse-width lower bound
suffices for both claimed counts. -/
theorem fails_of_small (hd : 0 < δ) (hb : δ ≤ 1) (hp : 0 < p) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hM : 1 ≤ M) (he : 0 < ε) (hu : ε ≤ 1/16)
    (hy : y = height (initial hd hb) n)
    (hm : M ≤ y) (hr : M ≤ y*clock/ε) (hh : M ≤ charge p y ε)
    (hx : ((C+10)*charge p y ε + (L+(size p:ℝ)))*δ < 1/8) :
    Fails hd hb n p ε C L M := by
  have hy' := (zero_le_one.trans hM).trans hm
  have ht : 0 ≤ clock := by linarith [clock_range.1]
  have hc := (zero_le_one.trans hM).trans hh
  have ha : ε ≤ y*clock := by simpa using (le_div_iff₀ he).mp (hM.trans hr)
  have hb' : 0 < Trajectory.rowMax rows := by rw [beta];norm_num
  have hp' := Trajectory.segments_pos p (by norm_num : (1:ℝ) ≤ 2) hb' hy' ht he ha
  unfold Fails
  dsimp only
  rw [← hy]
  obtain ⟨h₁,h₂⟩ := cost_zero (initial hd hb) p (size p)
    (sourceSegments p 2 (Trajectory.rowMax rows) y clock ε) hp
  refine ⟨he,ha,hp',hm,hr,hh,h₁,h₂,fun xs hw ho c h₃ =>
    hu.trans_lt (impossible hd hb xs hw ?_ c h₃)⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hd.le) hx
  rcases ho with h|h
  · linarith [(Nat.cast_nonneg (size p) : 0 ≤ (size p:ℝ))]
  have hh' := (rounded hp hy' he).2
  have h' : (xs.length:ℝ) ≤ (((sourceSegments p 2 (Trajectory.rowMax rows) y clock ε) *
      size p:ℕ):ℝ) := by exact_mod_cast h
  exact (h'.trans hh').trans (by nlinarith)

end Qatlib.Papers.TrotterSuzuki15.MainResults.Wall
