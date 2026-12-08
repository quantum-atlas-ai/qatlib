/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockLocalTerms
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeCompression

@[expose] public section

/-!
# Local operators in the physical three-local propagation block

[AharonovEtAl2007Adiabatic], Theorem 3.15 and §3.2.1, printed p. 17,
retain the diagonal clock tests and replace each transition by one
clock-bit flip coupled to the two gate wires.
-/

set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults

/-- Multiplying by a scalar preserves the local support and spectator identity. -/
theorem ClockWireLocal.scale {n L : ℕ} {S : Finset (Fin n)} {T : Finset (Fin L)}
    {A : Matrix (TotalBasis n L) (TotalBasis n L) ℂ}
    (ha : ClockWireLocal S T A) (z : ℂ) : ClockWireLocal S T (z • A) := by
  constructor
  · intro x y h
    simp only [Matrix.smul_apply, ha.zeroOutside x y h, smul_zero]
  · intro x y x' y' h hh hx hy
    simp only [Matrix.smul_apply, ha.entryEq x y x' y' h hh hx hy]

/-- Taking the adjoint of an operator preserves its explicit local support. -/
theorem ClockWireLocal.adjoint {n L : ℕ} {S : Finset (Fin n)} {T : Finset (Fin L)}
    {A : Matrix (TotalBasis n L) (TotalBasis n L) ℂ}
    (ha : ClockWireLocal S T A) : ClockWireLocal S T Aᴴ := by
  have hswap {x y : TotalBasis n L} (h : AgreeOffWirePair S T x y) :
      AgreeOffWirePair S T y x :=
    ⟨fun i hi => (h.1 i hi).symm, fun i hi => (h.2 i hi).symm⟩
  constructor
  · intro x y h
    rw [Matrix.conjTranspose_apply, ha.zeroOutside y x (fun hm => h (hswap hm)), star_zero]
  · intro x y x' y' h hh hx hy
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      ha.entryEq y x y' x' (hswap h) (hswap hh) hy hx]

/-- If the addressed and spectator wires each agree, the full configurations agree. -/
private theorem eq_of_wire_pair {n L : ℕ} {S : Finset (Fin n)} {T : Finset (Fin L)}
    {x y : TotalBasis n L} (ho : AgreeOffWirePair S T x y) (hi : AgreeOnWirePair S T x y) :
    x = y := by
  apply Prod.ext <;> funext i
  · by_cases hm : i ∈ S
    · exact hi.1 i hm
    · exact ho.1 i hm
  · by_cases hm : i ∈ T
    · exact hi.2 i hm
    · exact ho.2 i hm

/-- A clock-only diagonal projector depends on the wires read by its test. -/
private theorem clock_only_local {n L : ℕ} (T : Finset (Fin L)) (P : ClockBasis L → Prop)
    [DecidablePred P] (hp : ∀ x y, AgreeOnWires T x y → (P x ↔ P y)) :
    ClockWireLocal (∅ : Finset (Fin n)) T (basisProj (liftClock n L P)) := by
  constructor
  · intro x y h
    have hh : x ≠ y := by
      rintro rfl
      exact h ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    simp [basisProj, hh]
  · intro x y x' y' ho ho' hx hy
    have hh (u v : TotalBasis n L) : AgreeOnWirePair (∅ : Finset (Fin n)) T u v ↔
        AgreeOnWires T u.2 v.2 := by
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨fun i hi => (Finset.notMem_empty i hi).elim, h⟩
    have heq : x = y ↔ x' = y' := by
      constructor
      · intro h
        apply eq_of_wire_pair ho'
        apply (hh x' y').2
        intro i hi
        exact (hx.2 i hi).symm.trans ((congrArg (fun a : TotalBasis n L => a.2 i) h).trans (hy.2 i hi))
      · intro h
        apply eq_of_wire_pair ho
        apply (hh x y).2
        intro i hi
        exact (hx.2 i hi).trans ((congrArg (fun a : TotalBasis n L => a.2 i) h).trans (hy.2 i hi).symm)
    exact ite_congr (propext (and_congr heq (hp x.2 x'.2 hx.2))) (fun _ => rfl) (fun _ => rfl)

/-- The diagonal before-step and after-step tests need only their clock wires. -/
theorem source_three_diagonals_local {n L : ℕ} (hL : 2 ≤ L) (l : Fin L) :
    ClockWireLocal (∅ : Finset (Fin n)) (propagationClockWires l)
      (basisProj (liftClock n L (prevPattern n L hL l))) ∧
    ClockWireLocal (∅ : Finset (Fin n)) (propagationClockWires l)
      (basisProj (liftClock n L (nextPattern n L hL l))) := by
  exact ⟨clock_only_local _ _ (fun x y h => (propagation_patterns_on_wires (n := n) hL l x y h).1),
    clock_only_local _ _ (fun x y h => (propagation_patterns_on_wires (n := n) hL l x y h).2)⟩

/-- The physical forward term only addresses the two gate wires and the flipped clock wire. -/
theorem source_three_forward_local {n L : ℕ} (g : TwoQubitGate n) (l : Fin L) :
    ClockWireLocal {g.i, g.j} {l} (sourceForwardThree (gateMatrix g) l) := by
  classical
  have hClk (x y : TotalBasis n L)
      (h : AgreeOffWirePair {g.i, g.j} {l} x y) : ClockSpectatorsAgree l x.2 y.2 := by
    intro i hi
    exact h.2 i (by simpa only [Finset.mem_singleton] using hi)
  have hGate (x y : TotalBasis n L)
      (h : AgreeOffWirePair {g.i, g.j} {l} x y) :
      gateMatrix g x.1 y.1 = g.W (x.1 g.i, x.1 g.j) (y.1 g.i, y.1 g.j) := by
    unfold gateMatrix
    apply ite_eq_left
    intro i hi hj
    exact h.1 i (by simp [hi, hj])
  constructor
  · intro x y hOff
    by_cases hh : ClockSpectatorsAgree l x.2 y.2
    · have hG : ¬ (∀ i : Fin n, i ≠ g.i → i ≠ g.j → x.1 i = y.1 i) := by
        intro h
        apply hOff
        constructor
        · intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          exact h i hi.1 hi.2
        · intro i hi
          exact hh i (by simpa only [Finset.mem_singleton] using hi)
      simp [sourceForwardThree, localClockPairOp, clockPairOp, gateMatrix, hh, hG]
    · simp [sourceForwardThree, localClockPairOp, hh]
  · intro x y x' y' ho ho' hx hy
    simp only [sourceForwardThree, localClockPairOp, clockPairOp, hClk x y ho, hClk x' y' ho',
      ite_true, hGate x y ho, hGate x' y' ho', hx.2 l (by simp), hy.2 l (by simp),
      hx.1 g.i (by simp), hx.1 g.j (by simp), hy.1 g.i (by simp), hy.1 g.j (by simp)]

end Qatlib.Papers.AdiabEquiv04.MainResults
