/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseFreshCells
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout.PhaseDyadicBitAssembly

@[expose] public section

/-!
# Addressed dyadic lift for a measured octant

[Kitaev1995], Lemma 10. The two borrow stages and the nonzero flag
update operate directly on the preceding numerator's summary and the
three measured octant bits. Every intermediate has a fresh address.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout

/-- An addressed lift produces the next high bit and the updated
nonzero flag, reserving eleven borrow wires and one flag wire. -/
def phaseFreshDyadicLift {n : ℕ} (s : Fin 3 → Fin n) (a b nz : Fin n) :
    PhaseFreshBlock n (fun m => Fin m × Fin m) :=
  let p₁ := (PhaseFreshProgram.empty n).push (.unary true (s 0))
  let p₂ := p₁.push (.binary .or a.castSucc nz.castSucc)
  let p₃ := p₂.push (.binary .and a.castSucc.castSucc nz.castSucc.castSucc)
  let p₄ := p₃.push (.binary .and (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc)
  let p₅ := p₄.push (.binary .or (Fin.last (n+2)).castSucc (Fin.last (n+3)))
  let p₆ := p₅.push (.binary .or (b.castAdd 5) (Fin.last (n+4)))
  let p₇ := p₆.push (.binary .and (b.castAdd 6) (Fin.last (n+4)).castSucc)
  let p₈ := p₇.push (.binary .and ((s 1).castAdd 7) (Fin.last (n+5)).castSucc)
  let p₉ := p₈.push (.binary .or (Fin.last (n+6)).castSucc (Fin.last (n+7)))
  let p₁₀ := p₉.push (.binary .xor ((s 2).castAdd 9) ((s 1).castAdd 9))
  let p₁₁ := p₁₀.push (.binary .xor (Fin.last (n+9)) (Fin.last (n+8)).castSucc)
  let p₁₂ := p₁₁.push (.binary .or (a.castAdd 11) (nz.castAdd 11))
  ⟨n+12, p₁₂, ((Fin.last (n+10)).castSucc, Fin.last (n+11))⟩

/-- Reading the address at offset one sees the original bit through a
single newly appended wire. -/
private theorem phase_dyadic_lift_cast_add_one {n : ℕ} (x : Reg n) (v : Bool) (j : Fin n) :
    (Fin.snoc x v : Reg (n+1)) (j.castAdd 1) = x j :=
  Fin.snoc_castSucc (α := fun _ => Bool) v x j

/-- The two result addresses implement the counted dyadic update
bit for bit, with exactly twelve fresh Boolean workspace positions. -/
theorem phase_fresh_dyadic_lift_eval {n : ℕ} (s : Fin 3 → Fin n) (a b nz : Fin n) (x : Reg n) :
    let p := phaseFreshDyadicLift s a b nz
    let y := p.program.run x
    p.size = n+12 ∧
      y p.outputs.1 = phaseDyadicHighBit (x (s 0)) (x (s 1)) (x (s 2)) (x a) (x b) (x nz) ∧
      y p.outputs.2 = (x a || x nz) := by
  simp [phaseFreshDyadicLift, PhaseFreshProgram.run, PhaseFreshGate.eval, PhaseBoolBinary.eval,
    phaseDyadicHighBit, phaseDyadicBorrow, phase_dyadic_lift_cast_add_one]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
