/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Qatlib.Concepts.Circuit.Words.CircuitLang.QueryWords
public import Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm.CyclicVariablePhase

@[expose] public section

/-!
# Coherent variable-modulus Fourier interaction

[Kitaev1995], Section 5, p. 21. Read the inputs coherently,
apply the binary phase to the quotient wires, and erase the
quotient. The phase accuracy is common to all positive moduli.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational
open Qatlib.Concepts.CircuitLang.QueryWords
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.AbelianStabil95.AbelianStabil.PhaseReadout
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

/-- A unit scalar with angle measured in radians. -/
def cyclicPhasor (θ : ℝ) : ℂ := Complex.exp (Complex.I * (θ : ℂ))

/-- The one-qubit phase applies a scalar only to the bit-one component. -/
def cyclicBitPhase (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then cyclicPhasor θ else 1

/-- The phase gate has magnitude one in both diagonal entries. -/
private theorem cyclic_bit_phase_unitary (θ : ℝ) : cyclicBitPhase θ ∈ Matrix.unitaryGroup Bool ℂ :=
  diagonal_mem_unitaryGroup _ fun b => by
    cases b <;> simp [cyclicPhasor,Complex.norm_exp_I_mul_ofReal]

/-- The addressed phase keeps its full input basis vector unchanged. -/
private theorem cyclic_bit_phase_ket {N : ℕ} (θ : ℝ) (i : Fin N) (x : Reg N) :
    ApplyGate (wireGate N i (cyclicBitPhase θ)) (Ket x) =
      cyclicPhasor (θ*(x i).toNat) • Ket x := by
  rw [applyGate_wireGate_ket]
  cases hb : x i
  · have hkeep : Function.update x i false = x := hb ▸ Function.update_eq_self i x
    simp [cyclicBitPhase,cyclicPhasor,hkeep]
  · have hkeep : Function.update x i true = x := hb ▸ Function.update_eq_self i x
    simp [cyclicBitPhase,cyclicPhasor,hkeep]

/-- Linear evolution carries any scalar through the remaining gate list. -/
private theorem cyclic_run_smul {N : ℕ} (G : Circuit (Reg N)) (c : ℂ) (v : QState (Reg N)) :
    Run 1 G (c • v) = c • Run 1 G v := by
  induction G generalizing v with
  | nil => rfl
  | cons a gs ih => cases a <;> simp only [Run,reflectionApplyGate_smul,ih]

/-- Apply constant one-wire phases with positional little-endian weights. -/
def cyclicDyadicWord {N : ℕ} (θ : ℝ) : List (Fin N) → Circuit (Reg N)
  | [] => []
  | i::is => .gate (wireGate N i (cyclicBitPhase θ)) :: cyclicDyadicWord (2*θ) is

/-- The dyadic word is native and its cost is the number of addressed bits. -/
private theorem cyclic_dyadic_resources {N : ℕ} (θ : ℝ) (is : List (Fin N)) :
    IsUnitaryCircuit (cyclicDyadicWord θ is) ∧ QueryCount (cyclicDyadicWord θ is) = 0 ∧
      GateCount (cyclicDyadicWord θ is) = is.length := by
  induction is generalizing θ with
  | nil => simp [cyclicDyadicWord]
  | cons i is ih =>
    obtain ⟨hu,hquery,hcost⟩ := ih (2*θ)
    exact ⟨(isUnitaryCircuit_gate _ _).mpr ⟨wireGate_unitary N i _ (cyclic_bit_phase_unitary θ),hu⟩,
      hquery,congrArg (·+1) hcost⟩

/-- The real angles add as ordinary little-endian integer weights. -/
private theorem cyclic_dyadic_on_ket {N : ℕ} (θ : ℝ) (is : List (Fin N)) (x : Reg N) :
    Run 1 (cyclicDyadicWord θ is) (Ket x) =
      cyclicPhasor (θ*binomialBitValue (is.map x)) • Ket x := by
  induction is generalizing θ with
  | nil => simp [cyclicDyadicWord,binomialBitValue,cyclicPhasor]
  | cons i is ih =>
    simp only [cyclicDyadicWord,Run,cyclic_bit_phase_ket,cyclic_run_smul,ih,smul_smul,
      List.map_cons,binomialBitValue,cyclicPhasor,← Complex.exp_add]
    congr 3
    push_cast
    ring

/-- The exponential on the unit circle is one-Lipschitz in its real angle. -/
private theorem cyclic_angle_error (a b : ℝ) :
    ‖cyclicPhasor a-cyclicPhasor b‖ ≤ |a-b| := by
  have he : cyclicPhasor a-cyclicPhasor b = cyclicPhasor b*(cyclicPhasor (a-b)-1) := by
    rw [mul_sub,mul_one,cyclicPhasor,cyclicPhasor,cyclicPhasor,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he,norm_mul]
  simp only [cyclicPhasor,Complex.norm_exp_I_mul_ofReal,one_mul,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The implemented phase has the same precision for every positive divisor. -/
theorem cyclic_interaction_phase_error (q x y p : ℕ) (hq : 0 < q) :
    let θ := 2*Real.pi/(2 : ℝ)^p
    let k := 2^p*(x*y)/q
    ‖cyclicPhasor (θ*k)-cyclicPhasor (2*Real.pi*((x : ℝ)*y/q))‖ ≤ θ := by
  let r := ((x : ℝ)*y/q)-((2^p*(x*y)/q : ℕ) : ℝ)/(2 : ℝ)^p
  obtain ⟨h0,h1⟩ := cyclic_phase_floor_fraction_error x y q p hq
  have h0' : 0 ≤ r := by
    have hh := (Rat.cast_nonneg (K := ℝ)).mpr h0
    push_cast at hh
    exact hh
  have h1' : r < 1/(2 : ℝ)^p := by
    have hh := (Rat.cast_lt (K := ℝ)).mpr h1
    push_cast at hh
    exact hh
  have hπ : 0 ≤ 2*Real.pi := by positivity
  have hr : 2*Real.pi*r ≤ (2*Real.pi)/(2 : ℝ)^p := by
    calc
      _ ≤ (2*Real.pi)*(1/(2 : ℝ)^p) := mul_le_mul_of_nonneg_left h1'.le hπ
      _ = _ := by rw [mul_one_div]
  refine (cyclic_angle_error _ _).trans ?_
  have he : 2*Real.pi/(2 : ℝ)^p*((2^p*(x*y)/q : ℕ) : ℝ) -
      2*Real.pi*((x : ℝ)*y/q) = -(2*Real.pi*r) := by
    unfold r
    ring
  rw [he,abs_neg,abs_of_nonneg (mul_nonneg hπ h0')]
  exact hr

/-- Compute the quotient, phase its output wires, then reverse the
entire Boolean word. All addresses are independent of the data values. -/
def cyclicVariableInteraction {N : ℕ} (w p : ℕ) (qs xs ys : List (Fin N)) (z one : Fin N) :
    let f := cyclicFreshPhaseFloor w p qs xs ys z one
    Circuit (Reg (f.size+f.outputs.length)) :=
  let f := cyclicFreshPhaseFloor w p qs xs ys z one
  let d := f.outputs.length
  let gs := phaseCleanWord (f.program.address (Nat.le_add_right f.size d)) (phaseFreshLayout f.outputs.get)
  let os := List.ofFn (Fin.natAdd f.size : Fin d → Fin (f.size+d))
  (phaseClassicalCircuit gs ++ cyclicDyadicWord (2*Real.pi/(2 : ℝ)^p) os) ++ phaseClassicalCircuit gs.reverse

/-- The single native word applies the rounded interaction on every
positive modulus branch, keeping all register and work addresses. -/
theorem cyclic_variable_interaction_ket {N : ℕ} (w p : ℕ) (qs xs ys : List (Fin N)) (z one : Fin N)
    (hqw : qs.length ≤ w) (hxw : xs.length ≤ w) (hyw : ys.length ≤ w)
    (v : Reg ((cyclicFreshPhaseFloor w p qs xs ys z one).size +
      (cyclicFreshPhaseFloor w p qs xs ys z one).outputs.length)) :
    let f := cyclicFreshPhaseFloor w p qs xs ys z one
    let d := f.outputs.length
    let x : Reg N := fun i => v (i.castLE (f.program.bound.trans (Nat.le_add_right f.size d)))
    (∀ i, N ≤ i.val → i.val < f.size → v i = false) →
    (∀ j : Fin d, v (Fin.natAdd f.size j) = false) →
    x z = false → x one = true → 0 < binomialBitValue (phaseReadWires x qs) →
    let θ := 2*Real.pi/(2 : ℝ)^p
    let word := cyclicVariableInteraction w p qs xs ys z one
    let q := binomialBitValue (phaseReadWires x qs)
    let a := binomialBitValue (phaseReadWires x xs)
    let b := binomialBitValue (phaseReadWires x ys)
    IsUnitaryCircuit word ∧ QueryCount word = 0 ∧
      GateCount word ≤ 132*w^2+12*((p+3*w)*(14*(w+1)))+3*(p+3*w) ∧
      ∃ c : ℂ, Run 1 word (Ket v) = c • Ket v ∧
        ‖c-cyclicPhasor (2*Real.pi*((a : ℝ)*b/q))‖ ≤ θ := by
  let f := cyclicFreshPhaseFloor w p qs xs ys z one
  let d := f.outputs.length
  let x : Reg N := fun i => v (i.castLE (f.program.bound.trans (Nat.le_add_right f.size d)))
  let qsval := binomialBitValue (phaseReadWires x qs)
  let xval := binomialBitValue (phaseReadWires x xs)
  let yval := binomialBitValue (phaseReadWires x ys)
  let gs := phaseCleanWord (f.program.address (Nat.le_add_right f.size d)) (phaseFreshLayout f.outputs.get)
  let os := List.ofFn (Fin.natAdd f.size : Fin d → Fin (f.size+d))
  let θ := 2*Real.pi/(2 : ℝ)^p
  change (∀ i, N ≤ i.val → i.val < f.size → v i = false) →
    (∀ j : Fin d, v (Fin.natAdd f.size j) = false) →
    x z = false → x one = true → 0 < qsval → _
  intro hw hzero hz ho hq
  obtain ⟨_,hlen,_⟩ := cyclic_fresh_phase_floor_spec w p qs xs ys z one x hz ho hqw hxw hyw hq
  obtain ⟨_,_,hcost,bv,hrun,_,hval⟩ :=
    cyclic_variable_phase_floor_on_ket w p qs xs ys z one hqw hxw hyw v hw hzero hz ho hq
  obtain ⟨hu,hg,hquery⟩ := phase_classical_circuit_resources gs
  obtain ⟨hu',hg',hquery'⟩ := phase_classical_circuit_resources gs.reverse
  obtain ⟨hphase,hqp,hgp⟩ := cyclic_dyadic_resources θ os
  change GateCount (phaseClassicalCircuit gs) ≤ _ at hcost
  change d ≤ p+3*w at hlen
  change Run 1 (phaseClassicalCircuit gs) (Ket v) = Ket bv at hrun
  have hket := (phase_classical_circuit_on_ket gs v).symm.trans hrun
  have hbeq : phaseRunClassical gs v = bv := by
    by_contra! h
    have he := congrFun hket bv
    rw [ket_ne h.symm,ket_self] at he
    exact zero_ne_one he
  have hrev : Run 1 (phaseClassicalCircuit gs.reverse) (Ket bv) = Ket v := by
    rw [phase_classical_circuit_on_ket,← hbeq,phase_run_classical_reverse]
  have hd : os.length = d := List.length_ofFn
  have hval' : binomialBitValue (os.map bv) = 2^p*(xval*yval)/qsval := by
    change binomialBitValue ((List.ofFn (Fin.natAdd f.size : Fin d → Fin (f.size+d))).map bv) = _
    rw [List.map_ofFn]
    exact hval
  let W := (phaseClassicalCircuit gs ++ cyclicDyadicWord θ os) ++ phaseClassicalCircuit gs.reverse
  change IsUnitaryCircuit W ∧ QueryCount W = 0 ∧ GateCount W ≤ _ ∧
    ∃ c, Run 1 W (Ket v) = c • Ket v ∧ ‖c-cyclicPhasor (2*Real.pi*((xval : ℝ)*yval/qsval))‖ ≤ θ
  refine ⟨(isUnitaryCircuit_append _ _).mpr ⟨(isUnitaryCircuit_append _ _).mpr ⟨hu,hphase⟩,hu'⟩,
    ?_,?_,cyclicPhasor (θ*((2^p*(xval*yval)/qsval : ℕ) : ℝ)),?_,?_⟩
  · dsimp only [W]
    rw [queryCount_append,queryCount_append,hquery,hqp,hquery']
  · dsimp only [W]
    rw [gateCount_append,gateCount_append,hgp,hd,hg',List.length_reverse,← hg]
    exact (Nat.add_le_add (Nat.add_le_add hcost hlen) hcost).trans_eq (by ring)
  · dsimp only [W]
    rw [run_append,run_append,hrun,cyclic_dyadic_on_ket,cyclic_run_smul,hrev,hval']
  · exact cyclic_interaction_phase_error qsval xval yval p hq

/-- The same word applies the variable-modulus interaction to arbitrary
joint amplitudes supported on the initialized register subspace. -/
theorem cyclic_variable_interaction_state {N : ℕ} (w p : ℕ) (qs xs ys : List (Fin N)) (z one : Fin N)
    (hqw : qs.length ≤ w) (hxw : xs.length ≤ w) (hyw : ys.length ≤ w) :
    let f := cyclicFreshPhaseFloor w p qs xs ys z one
    let d := f.outputs.length
    let input : Reg (f.size+d) → Reg N :=
      fun v i => v (i.castLE (f.program.bound.trans (Nat.le_add_right f.size d)))
    let value := fun v ws => binomialBitValue (phaseReadWires (input v) ws)
    let θ := 2*Real.pi/(2 : ℝ)^p
    ∀ ψ : QState (Reg (f.size+d)),
      (∀ i, ψ i ≠ 0 →
        (∀ j, N ≤ j.val → j.val < f.size → i j = false) ∧
        (∀ j : Fin d, i (Fin.natAdd f.size j) = false) ∧
        input i z = false ∧ input i one = true ∧ 0 < value i qs) →
      ∑ i, ‖Run 1 (cyclicVariableInteraction w p qs xs ys z one) ψ i -
        cyclicPhasor (2*Real.pi*((value i xs : ℝ)*value i ys/value i qs))*ψ i‖^2 ≤
        θ^2*(∑ i, ‖ψ i‖^2) := by
  let f := cyclicFreshPhaseFloor w p qs xs ys z one
  let d := f.outputs.length
  let W := cyclicVariableInteraction w p qs xs ys z one
  let input : Reg (f.size+d) → Reg N :=
    fun v i => v (i.castLE (f.program.bound.trans (Nat.le_add_right f.size d)))
  let value := fun v ws => binomialBitValue (phaseReadWires (input v) ws)
  let θ := 2*Real.pi/(2 : ℝ)^p
  let u : Reg (f.size+d) → ℂ := fun i =>
    cyclicPhasor (2*Real.pi*((value i xs : ℝ)*value i ys/value i qs))
  change ∀ ψ : QState (Reg (f.size+d)),
    (∀ i, ψ i ≠ 0 →
      (∀ j, N ≤ j.val → j.val < f.size → i j = false) ∧
      (∀ j : Fin d, i (Fin.natAdd f.size j) = false) ∧
      input i z = false ∧ input i one = true ∧ 0 < value i qs) →
    ∑ i, ‖Run 1 W ψ i-u i*ψ i‖^2 ≤ θ^2*(∑ i, ‖ψ i‖^2)
  intro ψ hψ
  have hb (i : Reg (f.size+d)) (hi : ψ i ≠ 0) :
      ∃ c : ℂ, Run 1 W (Ket i) = c • Ket i ∧ ‖c-u i‖ ≤ θ := by
    obtain ⟨hw,h0,hz,h1,hq⟩ := hψ i hi
    obtain ⟨_,_,_,c,hc,he⟩ := cyclic_variable_interaction_ket w p qs xs ys z one hqw hxw hyw i hw h0 hz h1 hq
    exact ⟨c,hc,he⟩
  let M := (Denote 1 W).mulVecLin
  have hM : M ψ = ∑ i, ψ i • M (Ket i) := calc
    _ = M (∑ i, ψ i • Ket i) := congrArg M (state_ket_expansion ψ)
    _ = _ := by simp only [map_sum,map_smul]
  change ∑ i, ‖Run 1 W ψ i-u i*ψ i‖^2 ≤ θ^2*(∑ i, ‖ψ i‖^2)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [run_denote]
  change ‖M ψ i-u i*ψ i‖^2 ≤ _
  rw [hM,Finset.sum_apply,Finset.sum_eq_single i]
  · by_cases hi : ψ i = 0
    · simp [hi]
    · obtain ⟨c,hc,he⟩ := hb i hi
      have hci : M (Ket i) i = c := by
        change ApplyGate (Denote 1 W) (Ket i) i = c
        rw [← run_denote,hc]
        simp [Qatlib.Foundations.PureStateMath.Ket]
      simp only [Pi.smul_apply,smul_eq_mul,hci]
      rw [show ψ i*c-u i*ψ i = (c-u i)*ψ i by ring,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he 2) (sq_nonneg _)
  · intro j _ hji
    by_cases hj : ψ j = 0
    · simp [hj]
    · obtain ⟨c,hc,_⟩ := hb j hj
      have hc' : M (Ket j) = c • Ket j := by
        change ApplyGate (Denote 1 W) (Ket j) = _
        rw [← run_denote,hc]
      simp [hc',Qatlib.Foundations.PureStateMath.Ket,hji.symm]
  · exact fun h => (h (Finset.mem_univ _)).elim

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
