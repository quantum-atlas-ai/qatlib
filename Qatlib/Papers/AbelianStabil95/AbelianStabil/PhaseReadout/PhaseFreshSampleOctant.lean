/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshSampleCoordinates
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshSignedOctant

@[expose] public section

/-!
# A clean Q circuit from Hadamard samples to an octant

[Kitaev1995], Lemma 10. A single fresh program connects the two raw
sample blocks to the exact three-bit interval label. Only the label
is copied out, so the sample and temporary registers are preserved.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The addressed sample counts and coordinates are consumed directly
by the signed octant decision. -/
def phaseFreshSampleOctant {n : ℕ} (s : ℕ) (cs ss : Fin s → Fin n) (z one : Fin n) :
    PhaseFreshBlock n (fun m => Fin 3 → Fin m) :=
  let p := phaseFreshSampleCoordinates s cs ss z one
  let a := p.outputs.1
  let b := p.outputs.2
  let q := phaseFreshSignedOctant (s.size+2) a.magnitude b.magnitude
    (p.lift z) (p.lift one) a.negative b.negative
  ⟨q.size, p.program.then q.program, q.outputs⟩

/-- The three result addresses contain the paper's exact integer octant
label for the complete measured record. -/
theorem phase_fresh_sample_octant_spec {n s : ℕ} (cs ss : Fin s → Fin n) (z one : Fin n)
    (x : Reg n) (ω : Fin (s+s) → Bool) (hz : x z = false) (hone : x one = true)
    (hc : ∀ j, x (cs j) = ω (Fin.castAdd s j)) (hs : ∀ j, x (ss j) = ω (Fin.natAdd s j)) :
    let p := phaseFreshSampleOctant s cs ss z one
    let k := s.size+2
    p.size ≤ n+40*s+44*k^2+118*k+63 ∧
      ∀ j : Fin 3, p.program.run x (p.outputs j) = (phaseSampleOctant s ω).val.testBit j.val := by
  let p := phaseFreshSampleCoordinates s cs ss z one
  let a := p.outputs.1
  let b := p.outputs.2
  let k := s.size+2
  let q := phaseFreshSignedOctant k a.magnitude b.magnitude (p.lift z) (p.lift one) a.negative b.negative
  let u := p.program.run x
  let c := phaseSampleCoordinates s ω
  obtain ⟨hw, ha, hb, hna, hnb, hva, hvb⟩ :=
    phase_fresh_sample_coordinates_spec cs ss z one x ω hz hone hc hs
  have huz : u (p.lift z) = false := (phase_fresh_block_lift_value p x z).trans hz
  have huo : u (p.lift one) = true := (phase_fresh_block_lift_value p x one).trans hone
  obtain ⟨hw', h⟩ := phase_fresh_signed_octant_spec k a.magnitude b.magnitude
    (p.lift z) (p.lift one) a.negative b.negative u c.1 c.2 huz huo ha.le hb.le hva hvb hna hnb
  change p.size ≤ n+40*s+34*k at hw
  change q.size ≤ p.size+(44*k^2+84*k+63) at hw'
  constructor
  · change q.size ≤ n+40*s+44*k^2+118*k+63
    omega
  · intro j
    change (p.program.then q.program).run x (q.outputs j) = _
    rw [phase_fresh_then_run, phase_sample_octant_coordinates]
    exact h j

/-- The square of the arithmetic word length used by the classifier is
linear in the positive sample count. -/
theorem phase_sample_width_bounds {s : ℕ} (hs : 0 < s) :
    (s.size+2)^2 ≤ 9*s ∧ s.size+2 ≤ 3*s := by
  have hstep (j : ℕ) : (j+3)^2 ≤ 9*2^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      calc
        (j+1+3)^2 ≤ 2*(j+3)^2 := by nlinarith [Nat.zero_le j]
        _ ≤ 2*(9*2^j) := Nat.mul_le_mul_left 2 ih
        _ = 9*2^(j+1) := by rw [pow_succ]; ring
  have hsz := Nat.size_pos.mpr hs
  have hm : 2^(s.size-1) ≤ s := Nat.lt_size.mp (by omega)
  have hw : (s.size+2)^2 ≤ 9*s := by
    rw [show s.size+2 = (s.size-1)+3 by omega]
    exact (hstep (s.size-1)).trans (Nat.mul_le_mul_left 9 hm)
  refine ⟨hw, ?_⟩
  have hsmall : 3*(s.size+2) ≤ (s.size+2)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- The source-basis unitary with three contiguous octant result wires. -/
noncomputable def phaseSampleOctantCircuit {n : ℕ} (s : ℕ) (cs ss : Fin s → Fin n)
    (z one : Fin n) : Circuit (Reg ((phaseFreshSampleOctant s cs ss z one).size+3)) :=
  let p := phaseFreshSampleOctant s cs ss z one
  phaseFreshCircuit p.program p.outputs

/-- For every positive sample count, the actual classifier has linear
space and Q gate bounds in the number of samples and makes no queries. -/
theorem phase_sample_octant_circuit_resources {n s : ℕ} (cs ss : Fin s → Fin n) (z one : Fin n)
    (x : Reg n) (ω : Fin (s+s) → Bool) (hz : x z = false) (hone : x one = true) (hsize : 0 < s)
    (hc : ∀ j, x (cs j) = ω (Fin.castAdd s j)) (hs : ∀ j, x (ss j) = ω (Fin.natAdd s j)) :
    let p := phaseFreshSampleOctant s cs ss z one
    let q := phaseSampleOctantCircuit s cs ss z one
    IsUnitaryCircuit q ∧ QueryCount q = 0 ∧ p.size+3 ≤ n+856*s ∧ GateCount q ≤ 5121*s := by
  let p := phaseFreshSampleOctant s cs ss z one
  have hw : p.size ≤ n+40*s+44*(s.size+2)^2+118*(s.size+2)+63 :=
    (phase_fresh_sample_octant_spec cs ss z one x ω hz hone hc hs).1
  obtain ⟨hsq, hlin⟩ := phase_sample_width_bounds hsize
  obtain ⟨hu, hq, hg⟩ := phase_fresh_circuit_resources p.program p.outputs
  refine ⟨hu, hq, ?_, ?_⟩
  · change p.size+3 ≤ _
    omega
  · change GateCount (phaseFreshCircuit p.program p.outputs) ≤ _
    exact hg.trans (by omega)

/-- The clean output bank contains exactly the source label, and
all original sample bits and workspace bits are restored. -/
theorem phase_sample_octant_circuit_on_ket {n s : ℕ} (cs ss : Fin s → Fin n)
    (z one : Fin n) (ω : Fin (s+s) → Bool) :
    let p := phaseFreshSampleOctant s cs ss z one
    ∀ v : Reg (p.size+3),
      let x : Reg n := fun i => v (i.castLE (p.program.bound.trans (Nat.le_add_right p.size 3)))
      x z = false → x one = true →
      (∀ j, x (cs j) = ω (Fin.castAdd s j)) → (∀ j, x (ss j) = ω (Fin.natAdd s j)) →
      (∀ j : Fin 3, v (Fin.natAdd p.size j) = false) →
      (∀ i : Fin (p.size+3), n ≤ i.val → i.val < p.size → v i = false) →
      ∃ y : Reg (p.size+3),
        Run (1 : Matrix (Reg (p.size+3)) (Reg (p.size+3)) ℂ)
          (phaseSampleOctantCircuit s cs ss z one) (Ket v) = Ket y ∧
        (∀ i, i.val < p.size → y i = v i) ∧
        (∀ j : Fin 3, y (Fin.natAdd p.size j) = (phaseSampleOctant s ω).val.testBit j.val) := by
  intro p v x hz hone hc hs hresult hwork
  obtain ⟨hrun, hkeep, hout⟩ := phase_fresh_circuit_on_ket p.program p.outputs v hwork
  have h := (phase_fresh_sample_octant_spec cs ss z one x ω hz hone hc hs).2
  refine ⟨_, hrun, hkeep, ?_⟩
  intro j
  rw [hout j, hresult j, Bool.false_xor]
  exact h j

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
