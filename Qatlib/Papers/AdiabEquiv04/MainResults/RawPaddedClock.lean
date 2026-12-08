/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockPaddingInput
public import Qatlib.Papers.AdiabEquiv04.MainResults.ClockFrameInterpretation
public import Qatlib.Papers.AdiabEquiv04.MainResults.RawClockAccuracy
public import Qatlib.Papers.AdiabEquiv04.MainResults.RawClockSupport

@[expose] public section

/-!
# Readout on the actual padded circuit submitted to the compiler

For [AharonovEtAl2007Adiabatic], Theorem 3.1 and Lemma 3.10, the
binary compiler sees the same identity-padded gates as the quantum
construction. The padding is performed before wire normalization.
The restored output retains the original prefix's accuracy under this
order, although the normalized register is now sized for the padded list.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdiabEquiv04.MainResults.Model

namespace Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
namespace SourceCircuit

/-- The actual normalized gate sequence accounted for by the compiler frame. -/
def normalized {g : ℕ} (c : SourceCircuit g) : GateSeq (normalize c.keys).1 :=
  normalizedSeq (by have := c.two_le; omega : 0 < c.length) c.gates

/-- The original quantum output is unchanged by padding after its last gate. -/
theorem prefix_padding_eq {g : ℕ} (c : SourceCircuit g) (t : ℕ) (ht : t ≤ c.length) :
    alpha c.paddingGates t = alpha c.gates t := by
  suffices h : prefixU c.paddingGates t = prefixU c.gates t by
    simp only [alpha, h]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [prefix_succ, prefix_succ, c.padding_gate_before (by omega), ih (by omega)]

/-- The identity label continues to denote the actual matrix after padding. -/
theorem padded_table {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q) (identity : Fin g)
    (table : Fin g → GateBits → GateBits → ℂ)
    (hTable : ∀ (l : Fin c.length) row col, (c.gates l).W row col = table (c.labels l) row col)
    (hId : ∀ row col, (1 : Matrix GateBits GateBits ℂ) row col = table identity row col)
    (t : Fin (c.paddedLength q)) (row col : GateBits) :
    ((c.padded q hq identity).gates t).W row col = table ((c.padded q hq identity).labels t) row col := by
  by_cases h : t.val < c.length
  · change (c.paddingGates t).W row col = table (c.paddingLabels q identity t) row col
    rw [c.padding_gate_before h]
    simpa [paddingLabels, h] using hTable ⟨t.val, h⟩ row col
  · change (c.paddingGates t).W row col = table (c.paddingLabels q identity t) row col
    rw [(c.padding_gate_after (Nat.le_of_not_gt h)).2.2]
    simpa [paddingLabels, h] using hId row col

/-- Within the normalized padded prefix, identity gate matrices are still identity. -/
theorem normalized_padding_identity {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q)
    (identity : Fin g) (t : Fin (c.paddedLength q)) (h : c.length ≤ t.val) :
    ((c.padded q hq identity).normalized t).W = 1 := by
  let pc := c.padded q hq identity
  let l : Fin pc.length := t
  have hpos : 0 < pc.length := by have := pc.two_le; omega
  have hnorm := seq_at hpos pc.gates l
  have hW := congrArg (fun a : TwoQubitGate (normalize pc.keys).1 => a.W) hnorm
  exact hW.trans (c.padding_gate_after h).2.2

/-- Updating an identity gate to the same identity keeps its ordered wire pair. -/
private theorem replace_identity {n : ℕ} (a : TwoQubitGate n) (ha : a.W = 1) :
    { a with W := 1, unitary := one_mem _ } = a := by
  cases a
  cases ha
  rfl

/-- The source path is determined by its finite prefix, as shown by its finite sum. -/
private theorem source_path_mat_eq {n M : ℕ} (hM : 2 ≤ M) (a b : GateSeq n)
    (h : ∀ t : Fin M, a t = b t) (s : ℝ) :
    (sourcePath n M hM a s).mat = (sourcePath n M hM b s).mat := by
  have hs : (∑ t : Fin M, (sourceProp hM (gateMatrix (a t)) t).mat) =
      ∑ t : Fin M, (sourceProp hM (gateMatrix (b t)) t).mat := by
    exact Finset.sum_congr rfl (fun t _ => congrArg (fun g => (sourceProp hM (gateMatrix g) t).mat) (h t))
  simp only [sourcePath, Hamiltonian.path, Hamiltonian.add, Hamiltonian.realSmul, sourceFinal, hs]

/-- The physical evolution has the same finite-prefix dependence as the source Hamiltonian. -/
private theorem source_evolution_eq {n M : ℕ} (hM : 2 ≤ M) (a b : GateSeq n)
    (h : ∀ t : Fin M, a t = b t) (T : ℝ) :
    sourceHistoryEvolution n M hM a T = sourceHistoryEvolution n M hM b T := by
  have hH : (fun s : ℝ => (-Complex.I) • (sourcePath n M hM a (s / T)).mat) =
      (fun s : ℝ => (-Complex.I) • (sourcePath n M hM b (s / T)).mat) := by
    funext s
    rw [source_path_mat_eq hM a b h]
  unfold sourceHistoryEvolution
  rw [hH]

/-- The reciprocal budget uses positive error at most one and needs exactly the
compiled number of clock steps in the rounded source bound. -/
private theorem reciprocal_padding {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q) :
    let e : ℝ := 1 / (q : ℝ)
    0 < e ∧ e ≤ 1 ∧ ⌈2 * (c.length : ℝ) / e⌉₊ = c.paddedLength q := by
  intro e
  have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : 0 < (q : ℝ) := by linarith
  refine ⟨one_div_pos.mpr hqpos, (div_le_iff₀ hqpos).mpr (by simpa using hq'), ?_⟩
  have h : 2 * (c.length : ℝ) / e = (c.paddedLength q : ℝ) := by
    dsimp [e, paddedLength]
    push_cast
    field_simp [hqpos.ne']
  rw [h, Nat.ceil_natCast]

/-- A natural reciprocal budget represents arbitrary positive requested error
with at most a constant-factor increase in inverse capped accuracy. -/
theorem reciprocal_budget (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℕ, 1 ≤ q ∧ 1 / (q : ℝ) ≤ ε ∧ (q : ℝ) ≤ 2 / min ε 1 := by
  let e := min ε 1
  let q := ⌈1 / e⌉₊
  have he : 0 < e := lt_min hε zero_lt_one
  have he' : e ≤ 1 := min_le_right _ _
  have hc : 1 / e ≤ (q : ℝ) := Nat.le_ceil _
  have hl : 1 ≤ 1 / e := (le_div_iff₀ he).2 (by simpa using he')
  have hq : 1 ≤ q := by exact_mod_cast hl.trans hc
  have hqpos : 0 < (q : ℝ) := by positivity
  have hqErr : 1 / (q : ℝ) ≤ e := (div_le_iff₀ hqpos).2 (by
    have h := (div_le_iff₀ he).1 hc
    simpa only [mul_comm] using h)
  refine ⟨q, hq, hqErr.trans (min_le_left ε 1), ?_⟩
  have hUp := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / e)).le
  have heq : 2 / e = 2 * (1 / e) := by ring
  change (q : ℝ) ≤ 2 / e
  rw [heq]
  change (q : ℝ) ≤ 1 / e + 1 at hUp
  linarith

/-- Use the exact normalized Hamiltonians of the same padded input that
the compiler produces. The restored readout is within reciprocal
budget, and the time-energy cost is polynomial in source length and budget. -/
theorem compiled_padding_readout {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q)
    (identity : Fin g) :
    let pc := c.padded q hq identity
    let m := (normalize pc.keys).1
    let e : ℝ := 1 / (q : ℝ)
    let T := 7344 * (pc.length : ℝ) ^ 6 / (e / 2)
    let ρ := partialTrace (ketDensity (sourceHistoryEvolution m pc.length pc.two_le pc.normalized T))
    StateClose (restoreMap c.width pc.keys ρ) (alpha c.gates c.length) e ∧
      T * sSup ((fun s : ℝ => ‖(sourcePath m pc.length pc.two_le pc.normalized s).mat‖) ''
        Set.Icc 0 1) ≤ 9400320 * (c.length : ℝ) ^ 7 * (q : ℝ) ^ 8 := by
  intro pc m e T ρ
  obtain ⟨he, he1, hc⟩ := c.reciprocal_padding q hq
  have hceil : ⌈2 * (c.length : ℝ) / e⌉₊ = pc.length := hc
  have hmin : min e 1 = e := min_eq_left (show e ≤ 1 from he1)
  let N := ⌈2 * (c.length : ℝ) / min e 1⌉₊
  have hN : N = pc.length := by
    dsimp only [N]
    rw [hmin, hceil]
  let prepared (length : ℕ) (error : ℝ) :=
    ∃ hM : 2 ≤ length, StateClose
      (partialTrace (ketDensity (sourceHistoryEvolution m length hM
        (padGates pc.normalized c.length) (7344 * (length : ℝ) ^ 6 / (error / 2)))))
      (alpha pc.normalized c.length) e
  have hp : prepared pc.length e := by
    rw [← hN, ← hmin]
    exact source_padded_adiabatic_readout c.two_le pc.normalized e he
  obtain ⟨hM, hread⟩ := hp
  change StateClose (partialTrace (ketDensity
    (sourceHistoryEvolution m pc.length hM (padGates pc.normalized c.length) T)))
      (alpha pc.normalized c.length) e at hread
  have hprefix : ∀ t : Fin pc.length, padGates pc.normalized c.length t = pc.normalized t := by
    intro t
    by_cases ht : t.val < c.length
    · simp [padGates, ht]
    · simpa only [padGates, ite_eq_right ht] using
        replace_identity (pc.normalized t) (c.normalized_padding_identity q hq identity t (Nat.le_of_not_gt ht))
  rw [source_evolution_eq hM (padGates pc.normalized c.length) pc.normalized hprefix T] at hread
  have hLM : c.length ≤ pc.length := c.length_le_padded q hq
  have hstate := prefixes_match pc.gates pc.normalized
    (seq_at (by have := pc.two_le; omega : 0 < pc.length) pc.gates) c.length hLM
  change StateMatch pc.keys (alpha c.paddingGates c.length) (alpha pc.normalized c.length) at hstate
  rw [c.prefix_padding_eq c.length le_rfl] at hstate
  refine ⟨restore_close pc.keys _ _ hstate ρ e hread, ?_⟩
  have hw : m = 2 * pc.length := gate_width pc.length pc.gates
  have hw' : (m : ℝ) = 2 * (pc.length : ℝ) := by exact_mod_cast hw
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hMreal : (pc.length : ℝ) = 2 * (c.length : ℝ) * (q : ℝ) := by
    change (c.paddedLength q : ℝ) = _
    simp [paddedLength]
  have hqpos : 0 < (q : ℝ) := by positivity
  calc
    _ ≤ T * ((m : ℝ) + 3 * pc.length) :=
      mul_le_mul_of_nonneg_left (physical_path_sup_norm_le m pc.length pc.two_le pc.normalized) hT
    _ = _ := by
      dsimp only [T, e]
      rw [hw', hMreal]
      field_simp [hqpos.ne']
      ring

/-- The recovered endpoint address lists sum to the physical Hamiltonians
of the very same normalized padded circuit used for the readout. -/
theorem compiled_padding_endpoints {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q)
    (identity : Fin g) :
    let pc := c.padded q hq identity
    let m := (normalize pc.keys).1
    let last := pc.addresses.tail
    let first := ClockTermCode.clockInit :: last.drop pc.length
    let term := ClockTermCode.sourceMatrix pc.two_le pc.normalized
    (pc.output.filterMap readAddress) = ClockTermCode.encode (.clockInit :: last) ∧
      (first.map term).sum = (Hinit m pc.length pc.two_le).mat ∧
      (last.map term).sum = (sourceFinal m pc.length pc.two_le pc.normalized).mat ∧
      ∀ a ∈ first ++ last,
        Fintype.card (LocalClockBasis a.computationWires (a.clockWires pc.two_le)) ≤ 32 ∧
          embedClockKernel a.computationWires (a.clockWires pc.two_le)
            (localClockKernel a.computationWires (a.clockWires pc.two_le) (term a)) = term a := by
  intro pc m last first term
  exact ⟨pc.output_words.1, (raw_source_sound pc.two_le pc.gates).2.2⟩

/-- The supported relabeling result also applies when the history path
already contains the final finite gate list. -/
private theorem normalized_restoration {n M : ℕ} (gates : GateSeq n) (hM : 2 ≤ M) (T : ℝ) :
    let keys := gateKeys M gates
    let gs := normalizedSeq (by omega : 0 < M) gates
    let ρ := partialTrace (ketDensity (sourceHistoryEvolution (normalize keys).1 M hM gs T))
    restoreMap n keys ρ = restoreOp n keys * ρ * (restoreOp n keys)ᴴ := by
  intro keys gs ρ
  have h := padded_restore_action hM hM gates T
  have hp (t : Fin M) : padGates gs M t = gs t := by simp [padGates, t.isLt]
  have hE := source_evolution_eq hM (padGates gs M) gs hp T
  change restoreMap n keys (partialTrace (ketDensity
      (sourceHistoryEvolution (normalize keys).1 M hM (padGates gs M) T))) = _ at h
  rw [hE] at h
  exact h

/-- On the actual output of the compiled padded circuit, wire restoration
only relabels its supported basis and supplies the original idle zeros. -/
theorem compiled_padding_restoration {g : ℕ} (c : SourceCircuit g) (q : ℕ) (hq : 1 ≤ q)
    (identity : Fin g) (T : ℝ) :
    let pc := c.padded q hq identity
    let ρ := partialTrace
      (ketDensity (sourceHistoryEvolution (normalize pc.keys).1 pc.length pc.two_le pc.normalized T))
    restoreMap c.width pc.keys ρ = restoreOp c.width pc.keys * ρ * (restoreOp c.width pc.keys)ᴴ := by
  intro pc ρ
  exact normalized_restoration pc.gates pc.two_le T

end SourceCircuit
end Qatlib.Papers.AdiabEquiv04.MainResults.WireNormalize.ClockFrame
