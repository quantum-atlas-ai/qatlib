/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshOctantLabel
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshOctantPair

@[expose] public section

/-!
# Source-basis signed octant selection

[Kitaev1995], Lemma 10. Given the sign and magnitude wires for the two
measured coordinates, this circuit forms both exact comparisons and
copies the corresponding three-bit octant label to a clean register.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- Joins the magnitude comparison program with the signed octant table. -/
def phaseFreshSignedOctant {n : ℕ} (k : ℕ) (xs ys : List (Fin n)) (z one nx ny : Fin n) :
    PhaseFreshBlock n (fun m => Fin 3 → Fin m) :=
  let p := phaseFreshOctantPair k xs ys z one
  let q := phaseFreshOctantLabel (p.lift nx) (p.lift ny) (p.outputs 0) (p.outputs 1)
  ⟨q.size, p.program.then q.program, q.outputs⟩

/-- A true-characterization determines the Boolean output uniquely. -/
private theorem phase_boolean_from_true {u : Bool} {p : Prop} [Decidable p]
    (h : u = true ↔ p) : u = decide p := Bool.eq_iff_iff.mpr (h.trans (by rw [decide_eq_true_eq]))

/-- The addressed signed label is the integer classifier on the
specified coordinates, including origin and both threshold tie cases. -/
theorem phase_fresh_signed_octant_spec {n : ℕ} (k : ℕ) (xs ys : List (Fin n))
    (z one nx ny : Fin n) (x : Reg n) (a b : ℤ)
    (hz : x z = false) (hone : x one = true) (hx : xs.length ≤ k) (hy : ys.length ≤ k)
    (habs₀ : binomialBitValue (phaseReadWires x xs) = a.natAbs)
    (habs₁ : binomialBitValue (phaseReadWires x ys) = b.natAbs)
    (hsign₀ : x nx = decide (a < 0)) (hsign₁ : x ny = decide (b < 0)) :
    let r := phaseFreshSignedOctant k xs ys z one nx ny
    r.size ≤ n+(44*k^2+84*k+63) ∧
      ∀ j : Fin 3, r.program.run x (r.outputs j) = (phaseIntegerOctant a b).val.testBit j.val := by
  let p := phaseFreshOctantPair k xs ys z one
  let u := p.program.run x
  let q := phaseFreshOctantLabel (p.lift nx) (p.lift ny) (p.outputs 0) (p.outputs 1)
  obtain ⟨hsize, htest₀, htest₁⟩ := phase_fresh_octant_pair_spec k xs ys z one x hz hone hx hy
  change p.size ≤ n+(44*k^2+84*k+52) at hsize
  rw [habs₀, habs₁] at htest₀ htest₁
  obtain ⟨hn, hlabel⟩ := phase_fresh_octant_label_eval (p.lift nx) (p.lift ny)
    (p.outputs 0) (p.outputs 1) u
  change q.size = p.size+11 at hn
  constructor
  · change q.size ≤ _
    omega
  · intro j
    change (p.program.then q.program).run x (q.outputs j) = _
    rw [phase_fresh_then_run]
    have hxsign : u (p.lift nx) = decide (a < 0) :=
      (phase_fresh_block_lift_value p x nx).trans hsign₀
    have hysign : u (p.lift ny) = decide (b < 0) :=
      (phase_fresh_block_lift_value p x ny).trans hsign₁
    have h₀ : u (p.outputs 0) = decide ((a.natAbs+b.natAbs)^2 ≤ 2*a.natAbs^2) :=
      phase_boolean_from_true htest₀
    have h₁ : u (p.outputs 1) = decide ((a.natAbs+b.natAbs)^2 ≤ 2*b.natAbs^2) :=
      phase_boolean_from_true htest₁
    have h := hlabel j
    change q.program.run u (q.outputs j) =
      (phaseOctantFromSigns (u (p.lift nx)) (u (p.lift ny)) (u (p.outputs 0))
        (u (p.outputs 1))).val.testBit j.val at h
    rw [hxsign, hysign, h₀, h₁, phase_octant_from_signs_spec a b] at h
    exact h

/-- A clean Q circuit for the three-bit signed label. -/
noncomputable def phaseSignedOctantCircuit {n : ℕ} (k : ℕ) (xs ys : List (Fin n))
    (z one nx ny : Fin n) :
    Circuit (Reg ((phaseFreshSignedOctant k xs ys z one nx ny).size+3)) :=
  let r := phaseFreshSignedOctant k xs ys z one nx ny
  phaseFreshCircuit r.program r.outputs

/-- The real signed octant circuit is unitary and has the explicit
quadratic Q gate budget with no calls to the input permutation. -/
theorem phase_signed_octant_circuit_resources {n : ℕ} (k : ℕ) (xs ys : List (Fin n))
    (z one nx ny : Fin n) (x : Reg n) (hz : x z = false) (hone : x one = true)
    (hx : xs.length ≤ k) (hy : ys.length ≤ k) :
    let r := phaseFreshSignedOctant k xs ys z one nx ny
    let c := phaseSignedOctantCircuit k xs ys z one nx ny
    IsUnitaryCircuit c ∧ QueryCount c = 0 ∧
      r.size+3 ≤ n+44*k^2+84*k+66 ∧ GateCount c ≤ 264*k^2+504*k+381 := by
  let p := phaseFreshOctantPair k xs ys z one
  let r := phaseFreshSignedOctant k xs ys z one nx ny
  have hs : p.size ≤ n+(44*k^2+84*k+52) :=
    (phase_fresh_octant_pair_spec k xs ys z one x hz hone hx hy).1
  have hr : r.size = p.size+11 := rfl
  obtain ⟨hu, hq, hg⟩ := phase_fresh_circuit_resources r.program r.outputs
  refine ⟨hu, hq, ?_, ?_⟩
  · change r.size+3 ≤ _
    omega
  · change GateCount (phaseFreshCircuit r.program r.outputs) ≤ _
    exact hg.trans (by omega)

/-- The signed classifier writes the three exact label bits and
returns all input and work wires to their incoming basis state. -/
theorem phase_signed_octant_circuit_on_ket {n : ℕ} (k : ℕ) (xs ys : List (Fin n))
    (z one nx ny : Fin n) (a b : ℤ) (hx : xs.length ≤ k) (hy : ys.length ≤ k) :
    let r := phaseFreshSignedOctant k xs ys z one nx ny
    ∀ v : Reg (r.size+3),
      let x : Reg n := fun i => v (i.castLE (r.program.bound.trans (Nat.le_add_right r.size 3)))
      x z = false → x one = true →
      binomialBitValue (phaseReadWires x xs) = a.natAbs →
      binomialBitValue (phaseReadWires x ys) = b.natAbs →
      x nx = decide (a < 0) → x ny = decide (b < 0) →
      (∀ j : Fin 3, v (Fin.natAdd r.size j) = false) →
      (∀ i : Fin (r.size+3), n ≤ i.val → i.val < r.size → v i = false) →
      ∃ y : Reg (r.size+3),
        Run (1 : Matrix (Reg (r.size+3)) (Reg (r.size+3)) ℂ)
          (phaseSignedOctantCircuit k xs ys z one nx ny) (Ket v) = Ket y ∧
        (∀ i, i.val < r.size → y i = v i) ∧
        (∀ j : Fin 3, y (Fin.natAdd r.size j) = (phaseIntegerOctant a b).val.testBit j.val) := by
  intro r v x hz hone habs₀ habs₁ hsign₀ hsign₁ hclear hwork
  obtain ⟨hrun, hkeep, hout⟩ := phase_fresh_circuit_on_ket r.program r.outputs v hwork
  have h := (phase_fresh_signed_octant_spec k xs ys z one nx ny x a b hz hone hx hy
    habs₀ habs₁ hsign₀ hsign₁).2
  refine ⟨_, hrun, hkeep, ?_⟩
  intro j
  rw [hout j, hclear j, Bool.false_xor]
  exact h j

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
