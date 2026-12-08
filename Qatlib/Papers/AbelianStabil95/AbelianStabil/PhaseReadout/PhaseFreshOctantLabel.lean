/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshCells
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseIntegerOctants

@[expose] public section

/-!
# Addressed selection of the signed octant label

[Kitaev1995], Lemma 10. After computing the two square thresholds on the
coordinate magnitudes, eleven Boolean instructions select the three
octant bits from the thresholds and the original coordinate signs.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- The quadrant rotation of the two inclusive magnitude thresholds.
A set sign wire means the respective coordinate is negative. -/
def phaseOctantFromSigns (nx ny tx ty : Bool) : Fin 8 :=
  let xy : Fin 3 := if tx then 0 else if ty then 2 else 1
  let yx : Fin 3 := if ty then 0 else if tx then 2 else 1
  if nx then
    if ny then phaseShiftQuarterOctant 2 xy else phaseShiftQuarterOctant 1 yx
  else
    if ny then phaseShiftQuarterOctant 3 yx else phaseShiftQuarterOctant 0 xy

/-- The magnitude comparisons and sign wires select the same label as
the signed integer rule used to interpret the measured sample. -/
theorem phase_octant_from_signs_spec (x y : ℤ) :
    let a := x.natAbs
    let b := y.natAbs
    phaseOctantFromSigns (decide (x < 0)) (decide (y < 0))
      (decide ((a+b)^2 ≤ 2*a^2)) (decide ((a+b)^2 ≤ 2*b^2)) = phaseIntegerOctant x y := by
  have hxy : ((x.natAbs+y.natAbs)^2 ≤ 2*x.natAbs^2) ↔
      (((x.natAbs : ℤ)+(y.natAbs : ℤ))^2 ≤ 2*(x.natAbs : ℤ)^2) := by
    constructor <;> intro h <;> exact_mod_cast h
  have hyx : ((x.natAbs+y.natAbs)^2 ≤ 2*y.natAbs^2) ↔
      (((y.natAbs : ℤ)+(x.natAbs : ℤ))^2 ≤ 2*(y.natAbs : ℤ)^2) := by
    rw [add_comm (y.natAbs : ℤ)]
    constructor <;> intro h <;> exact_mod_cast h
  have hxa : (x.natAbs : ℤ) = if 0 ≤ x then x else -x := by
    split
    · exact Int.natAbs_of_nonneg ‹0 ≤ x›
    · rw [← Int.natAbs_neg x]
      exact Int.natAbs_of_nonneg (by omega)
  have hya : (y.natAbs : ℤ) = if 0 ≤ y then y else -y := by
    split
    · exact Int.natAbs_of_nonneg ‹0 ≤ y›
    · rw [← Int.natAbs_neg y]
      exact Int.natAbs_of_nonneg (by omega)
  have hxy' : (decide ((x.natAbs+y.natAbs)^2 ≤ 2*x.natAbs^2) = true) ↔
      (((x.natAbs : ℤ)+(y.natAbs : ℤ))^2 ≤ 2*(x.natAbs : ℤ)^2) := by
    rw [decide_eq_true_eq]
    exact hxy
  have hyx' : (decide ((x.natAbs+y.natAbs)^2 ≤ 2*y.natAbs^2) = true) ↔
      (((y.natAbs : ℤ)+(x.natAbs : ℤ))^2 ≤ 2*(y.natAbs : ℤ)^2) := by
    rw [decide_eq_true_eq]
    exact hyx
  have hsign (a : ℤ) : decide (a < 0) = !(decide (0 ≤ a)) := by
    by_cases h : 0 ≤ a
    · have h' := not_lt.mpr h
      simp [h, h']
    · have h' := lt_of_not_ge h
      simp [h, h']
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;>
    simp only [phaseOctantFromSigns, phaseIntegerOctant, phaseQuarterOctant, hsign, hxy', hyx',
      hx, hy, decide_false, decide_true, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_false, ite_true, hxa, hya, add_comm]

/-- The addressed three-output decision. Indices 1, 8 and 10 within the
eleven new wires contain the low, middle and high result respectively. -/
def phaseFreshOctantLabel {n : ℕ} (nx ny tx ty : Fin n) :
    PhaseFreshBlock n (fun m => Fin 3 → Fin m) :=
  let p₁ := (PhaseFreshProgram.empty n).push (.binary .or tx ty)
  let p₂ := p₁.push (.unary true (Fin.last n))
  let p₃ := p₂.push (.binary .xor nx.castSucc.castSucc ny.castSucc.castSucc)
  let p₄ := p₃.push (.unary true tx.castSucc.castSucc.castSucc)
  let p₅ := p₄.push (.binary .and (Fin.last (n+3)) (ty.castSucc.castSucc.castSucc.castSucc))
  let p₆ := p₅.push (.binary .or (Fin.last (n+3)).castSucc (ty.castSucc.castSucc.castSucc.castSucc.castSucc))
  let p₇ := p₆.push (.binary .xor (Fin.last (n+4)).castSucc (Fin.last (n+5)))
  let p₈ := p₇.push (.binary .and ((Fin.last (n+2)).castSucc.castSucc.castSucc.castSucc) (Fin.last (n+6)))
  let p₉ := p₈.push (.binary .xor ((Fin.last (n+4)).castSucc.castSucc.castSucc) (Fin.last (n+7)))
  let p₁₀ := p₉.push (.binary .and ((Fin.last (n+2)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) ((Fin.last (n+5)).castSucc.castSucc.castSucc))
  let p₁₁ := p₁₀.push (.binary .xor (nx.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) (Fin.last (n+9)))
  let low := (Fin.last (n+1)).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let middle := (Fin.last (n+8)).castSucc.castSucc
  let high := Fin.last (n+10)
  ⟨n+11, p₁₁, fun j => if j = 0 then low else if j = 1 then middle else high⟩

/-- The addressing realizes all three little-endian bits of the finite
octant table using exactly eleven assigned wires. -/
theorem phase_fresh_octant_label_eval {n : ℕ} (nx ny tx ty : Fin n) (x : Reg n) :
    let p := phaseFreshOctantLabel nx ny tx ty
    let r := phaseOctantFromSigns (x nx) (x ny) (x tx) (x ty)
    p.size = n+11 ∧ ∀ j : Fin 3, p.program.run x (p.outputs j) = r.val.testBit j.val := by
  refine ⟨rfl, ?_⟩
  intro j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by
    fin_cases j <;> decide
  rcases hj with rfl | rfl | rfl <;>
    cases hx : x nx <;> cases hy : x ny <;> cases htx : x tx <;> cases hty : x ty <;>
      simp [phaseFreshOctantLabel, PhaseFreshProgram.run, PhaseFreshGate.eval, PhaseBoolBinary.eval,
        phaseOctantFromSigns, hx, hy, htx, hty] <;> decide

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
