/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeCompile
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreeGateLabels
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockThreePadding
public import Qatlib.Papers.AdiabEquiv04.MainResults.RawPaddedClock

@[expose] public section

/-!
# Uniform three-local reduction and its output on the original wires

For [AharonovEtAl2007Adiabatic], Theorem 3.15, one reciprocal budget
determines the finite controller's endpoint frame and the physical
path whose output is restored to the original source register.
-/

set_option autoImplicit false
noncomputable section

open Matrix Turing
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame.SourceCircuit

/-- The fixed finite controller and the actual once-swept three-local
path use the same padded circuit, gate table, and penalty scale. -/
theorem uniform_reduction_three {g : ℕ} (c : SourceCircuit g) (ε : ℝ) (hε : 0 < ε)
    (identity : Fin g) (table : Fin g → GateBits → GateBits → ℂ)
    (hTable : ∀ (l : Fin c.length) row col, (c.gates l).W row col = table (c.labels l) row col)
    (hId : ∀ row col, (1 : Matrix GateBits GateBits ℂ) row col = table identity row col) :
    ∃ (q : ℕ) (hq : 1 ≤ q), 96 ≤ q ∧ 1 / (q : ℝ) ≤ ε ∧ (q : ℝ) ≤ 2 / min ε (1 / 96) ∧
      let pc := c.padded q hq identity
      let m := (normalize pc.keys).1
      let ext := Uniform.spare (ClockPad.outputCfg fallback (tagSymbol identity) c.padRest c.pairWord pc.input q).stk
      let stop := Uniform.terminal identity ext pc.output
      let out := stop.stk Uniform.outputPort
      let steps := 1 + c.padWork q + 1 + time pc.keys pc.tags pc.stencils + 1
      let J := (threePenalty (((stop.stk threeBudgetPort).length + 1) / 2) pc.length : ℝ)
      let T := 3760128 * (pc.length : ℝ) ^ 8 / ((1 / (q : ℝ)) / 4)
      let ρ := partialTrace (ketDensity (sourceThreeEvolution m pc.length pc.two_le pc.normalized J T))
      Uniform.At identity steps (Uniform.initial identity c.input q) stop ∧
      steps ≤ 1040063 * (((c.paddedLength q + 1) * (c.input.length + 1)) + 1) ^ 4 ∧
      readThreeGateLabels m pc.length pc.two_le out = some pc.tags ∧
      (∀ (l : Fin pc.length) row col, (pc.normalized l).W row col = table (pc.labels l) row col) ∧
      (∃ first last, decodeThree m pc.length out = some (first, last) ∧
        (first.map (ThreeClockTermCode.sourceMatrix pc.two_le pc.normalized J)).sum =
          (Hinit3 m pc.length pc.two_le J).mat ∧
        (last.map (ThreeClockTermCode.sourceMatrix pc.two_le pc.normalized J)).sum =
          (sourceFinalThree m pc.length pc.two_le pc.normalized J).mat ∧
        ∀ a ∈ first ++ last, a.computationWires.card + (a.clockWires pc.two_le).card ≤ 3 ∧
          embedClockKernel a.computationWires (a.clockWires pc.two_le)
            (localClockKernel a.computationWires (a.clockWires pc.two_le)
              (a.sourceMatrix pc.two_le pc.normalized J)) = a.sourceMatrix pc.two_le pc.normalized J) ∧
      m + pc.length = 6 * c.length * q ∧
      0 < T ∧ StateClose (restoreMap c.width pc.keys ρ) (alpha c.gates c.length) ε ∧
      T * sSup ((fun s : ℝ => ‖(sourcePathThree m pc.length pc.two_le pc.normalized J s).mat‖) '' Set.Icc 0 1) ≤
        (18800640 * 64 * (2 : ℝ) ^ 15) * (c.length : ℝ) ^ 15 * (q : ℝ) ^ 18 := by
  let e := min ε (1 / 96)
  have he : 0 < e := lt_min hε (by norm_num)
  have heCap : e ≤ 1 / 96 := min_le_right _ _
  have heOne : min e 1 = e := min_eq_left (heCap.trans (by norm_num))
  obtain ⟨q, hq, hErr, hqUpper⟩ := reciprocal_budget e he
  have hqR : 0 < (q : ℝ) := by positivity
  have hqLarge : 96 ≤ q := by
    have hp := (div_le_iff₀ hqR).1 (hErr.trans heCap)
    have hqLargeR : (96 : ℝ) ≤ q := by linarith
    exact_mod_cast hqLargeR
  rw [heOne] at hqUpper
  refine ⟨q, hq, hqLarge, hErr.trans (min_le_left _ _), hqUpper, ?_⟩
  dsimp only
  let pc := c.padded q hq identity
  let m := (normalize pc.keys).1
  let gs := pc.normalized
  obtain ⟨hrun, hsteps, hrec, hendpoints⟩ := c.uniform_compile_three q hq identity
  obtain ⟨_, hout, _⟩ := c.uniform_compile q hq identity
  have hL := c.length_le_padded q hq
  have hlen : pc.length = 2 * c.length * q := rfl
  have hPos : 0 < pc.length := (by decide : 0 < 2).trans_le pc.two_le
  have hw : m = 2 * pc.length := gate_width pc.length pc.gates
  have hPad (t : Fin pc.length) : padGates gs c.length t = gs t := by
    by_cases ht : t.val < c.length
    · simp [padGates, ht]
    · have hwg : (gs t).W = 1 := c.normalized_padding_identity q hq identity t (Nat.le_of_not_gt ht)
      simp only [padGates, ite_eq_right ht]
      congr 1
      exact hwg.symm
  have hJ : (threePenalty q pc.length : ℝ) =
      ((((1 / (q : ℝ)) / 4) ^ 2)⁻¹ * (pc.length : ℝ) ^ 6) :=
    three_penalty_eq q pc.length hq
  obtain ⟨hT, hRead, hcost⟩ :=
    source_three_compiled_sweep c.two_le pc.two_le gs q hqLarge hlen hw.le hPad
  refine ⟨hrun, hsteps, ?_, ?_, hendpoints, ?_, hT, ?_, ?_⟩
  · rw [hout]
    exact pc.read_three_gate_labels
  · intro l row col
    change (gs l).W row col = _
    rw [show gs l = normalizedGate pc.gates l from seq_at hPos pc.gates l]
    exact c.padded_table q hq identity table hTable hId l row col
  · change m + pc.length = _
    rw [hw, hlen]
    ring
  · rw [hrec, hJ]
    have hm := prefixes_match pc.gates gs (seq_at hPos pc.gates) c.length hL
    change StateMatch pc.keys (alpha c.paddingGates c.length) (alpha gs c.length) at hm
    rw [c.prefix_padding_eq c.length le_rfl] at hm
    obtain ⟨hherm, herr⟩ := restore_close pc.keys _ _ hm _ (1 / (q : ℝ)) hRead
    exact ⟨hherm, herr.trans (hErr.trans (min_le_left _ _))⟩
  · rw [hrec, hJ]
    exact hcost

end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame.SourceCircuit
