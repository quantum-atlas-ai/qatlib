/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.TruncTaylor14.TimeDependent.OrderedDiscard
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.ResetDiscard.TaylorDiscardSegment

@[expose] public section

/-!
# Coherent clock access for the ordered Taylor simulation

The time-dependent segment in [BerryEtAl2015Taylor], Eq. (28), has one
sampled time per letter. Each call to the supplied oracle applies one
unitary at the addressed sample and term label, or the identity on a blank
address. A reversible permutation computes the ordered address, then
uncomputes it after the query. It leaves the original tuple intact,
including all repeated samples.

The cost unit is a forward or inverse call to this coherent oracle. The
permutations implementing time ordering, state preparation, phases and
reflections count as fixed matrix instructions independently of width.
Elementary gate synthesis and the cost of constructing the supplied
sample oracle are separate questions.

## Main statements

* `decode_encode_time_label` and `route_from_bits` relate the address exchange
  to `K` binary time registers.
* `select_correct` and `amplified_correct` give the exact action on arbitrary
  data and label superpositions with the port initially blank.
* `direction_counts` separates forward and inverse calls in the amplified word.
* `run_eq` preserves the entire discarded map, while `clocked_simulation`
  gives the trace-norm error and operation totals for the same words.

## References

* [Berry et al., 2015][BerryEtAl2015Taylor], p. 4, Eqs. (26)–(28).
-/

noncomputable section

open Matrix
open scoped ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.FactorialTaylor
open Qatlib.Concepts.CoherentSim.TaylorEncoding
open Qatlib.Concepts.CoherentSim.ResetDiscard
open Qatlib.Concepts.CoherentSim.ResetDiscard.UnitaryBlockDiscardBound
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Papers.TruncTaylor14.TimeDependent.OrderedGrid
open Qatlib.Papers.TruncTaylor14.TimeDependent.OrderedDiscard

namespace Qatlib.Papers.TruncTaylor14.TimeDependent.ClockAccess

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K M r : ℕ}

/-- The original word or one of the two cancelling labels. -/
abbrev Label (J : Type) (M K : ℕ) := Word J M K ⊕ Bool

/-- A blank clock port or an address consisting of a time index and a summand. -/
abbrev Address (J : Type) (M : ℕ) := Option (Fin M × J)

/-- A single reusable clock port, the unmodified label and the data register. -/
abbrev Work (J I : Type) (M K : ℕ) := Address J M × (Label J M K × I)

-- Expose the product instance directly for the nested clock register.
local instance (priority := 10000) fastProd {α β : Type} [DecidableEq α] [DecidableEq β] :
    DecidableEq (α × β) := @instDecidableEqProd α β _ _

local instance (priority := 10000) fastLabel {J : Type} [DecidableEq J] {M K : ℕ} :
    DecidableEq (Label J M K) :=
  inferInstanceAs (DecidableEq (Word J M K ⊕ Bool))

local notation:70 A:70 " ⬝ₘ " B:71 =>
  @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B

/-- The `n`th address in matrix product order. Positions beyond the length
and the two padding labels leave the clock port inactive. -/
def address (n : ℕ) : Label J M K → Address J M
  | .inl ⟨k, x, y⟩ => if h : n < k.val then some (timeAt x ⟨n, h⟩, y ⟨n, h⟩) else none
  | .inr _ => none

/-- Store a word in its ordinary Taylor label and `K` binary clock registers.
Each clock uses `ceil(log₂ M)` bits. Unused slots carry zero. The reusable
port in `Work` is additional to these stored labels. -/
def encodeTimeLabel (w : Label J M K) :
    TaylorWordLabel J K × (Fin K → BitVec (Nat.clog 2 M)) :=
  match w with
  | .inl ⟨k, x, y⟩ =>
      (.inl ⟨k, y⟩, fun i => if hi : i.val < k.val then
        BitVec.ofNat _ (x ⟨i.val, hi⟩).val else 0)
  | .inr b => (.inr b, fun _ => 0)

/-- Read the active time slots. An invalid clock code is mapped to an
inactive label, so the map is total even when `M` is not a power of two. -/
def decodeTimeLabel (p : TaylorWordLabel J K × (Fin K → BitVec (Nat.clog 2 M))) : Label J M K :=
  match p.1 with
  | .inl ⟨k, y⟩ =>
      let raw := fun i : Fin k.val => (p.2 (i.castLE (Nat.le_of_lt_succ k.isLt))).toNat
      if h : ∀ i, raw i < M then .inl ⟨k, fun i => ⟨raw i, h i⟩, y⟩ else .inr false
  | .inr b => .inr b

omit [Fintype J] [DecidableEq J] in
/-- Decoding restores the exact label including the original time tuple.
For a one-point grid the clock registers have zero width. -/
theorem decode_encode_time_label (w : Label J M K) : decodeTimeLabel (encodeTimeLabel w) = w := by
  rcases w with ⟨k, x, y⟩ | b
  · let p := encodeTimeLabel (M := M) (K := K) (J := J) (.inl ⟨k, x, y⟩)
    have read (i : Fin k.val) :
        (p.2 (i.castLE (Nat.le_of_lt_succ k.isLt))).toNat = (x i).val := by
      have h : (x i).val < 2 ^ Nat.clog 2 M := (x i).isLt.trans_le
        (Nat.le_pow_clog (by decide : 1 < 2) M)
      simp [p, encodeTimeLabel, Nat.mod_eq_of_lt h]
    have valid (i : Fin k.val) :
        (p.2 (i.castLE (Nat.le_of_lt_succ k.isLt))).toNat < M := by
      rw [read]
      exact (x i).isLt
    change decodeTimeLabel p = _
    rw [decodeTimeLabel, show p.1 = .inl ⟨k, y⟩ from rfl]
    dsimp only
    rw [dite_eq_left valid]
    exact congrArg (fun z : Fin k.val → Fin M => Sum.inl (⟨k,z,y⟩ : Word J M K))
      (funext fun i => Fin.ext (read i))
  · rfl

omit [Fintype J] [DecidableEq J] in
/-- Distinct words do not collide in the binary clock layout. -/
theorem encodeTimeLabel_injective :
    Function.Injective (encodeTimeLabel (J := J) (M := M) (K := K)) :=
  Function.LeftInverse.injective decode_encode_time_label

/-- A coherent query, controlled by the clock port alone. The same matrix
is used for every letter of every order in the segment. -/
def clockQuery (V : Fin M → J → Matrix I I ℂ) (K : ℕ) :
    Matrix (Work J I M K) (Work J I M K) ℂ :=
  Select fun a : Address J M => Select fun _ : Label J M K =>
    match a with
    | none => 1
    | some (j, l) => V j l

/-- The clock oracle is unitary whenever all sample unitaries are. -/
theorem clockQuery_unitary (V : Fin M → J → Matrix I I ℂ) (K : ℕ)
    (hV : ∀ j l, V j l ∈ unitaryGroup I ℂ) :
    clockQuery V K ∈ unitaryGroup _ ℂ := by
  apply select_unitary
  rintro (_ | ⟨j, l⟩) <;> apply select_unitary
  · exact fun _ => one_mem _
  · exact fun _ => hV j l

/-- Initialize the reusable port to blank. -/
def clean (J I : Type) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] (M K : ℕ) :
    Matrix (Work J I M K) (Label J M K × I) ℂ :=
  encodingFiber none

/-- Exchange blank with the calculated address, preserving the input label and data. -/
def route (n : ℕ) (x : Work J I M K) : Work J I M K :=
  (taylorSwapAddr none (address n x.2.1) x.1, x.2)

omit [Fintype I] [DecidableEq I] [Fintype J] in
private theorem twice (n : ℕ) :
    Function.Involutive (route (J := J) (I := I) (M := M) (K := K) n) := by
  rintro ⟨a, b⟩
  exact congrArg (fun p => (p, b)) (taylorSwapAddr_involutive none (address n b.1) a)

omit [Fintype I] [DecidableEq I] [Fintype J] in
/-- The physical address exchange can read the stored binary clocks.
It is reversible and realizes `route` without changing the stored tuple. -/
theorem route_from_bits (n : ℕ) (w : Label J M K) (i : I) :
    let exchange := taylorSwapAddr none (address n (decodeTimeLabel (encodeTimeLabel w)))
    Function.Involutive exchange ∧ ∀ a, route n (a, w, i) = (exchange a, w, i) := by
  rw [decode_encode_time_label]
  exact ⟨taylorSwapAddr_involutive _ _, fun _ => rfl⟩

private def frame (f : Label J M K → Address J M) :
    Matrix (Work J I M K) (Label J M K × I) ℂ :=
  Matrix.of fun y x => if y = (f x.1, x) then 1 else 0

private theorem frame_const :
    frame (K := K) (J := J) (M := M) (I := I) (fun _ => none) = clean J I M K := by
  ext x y
  rw [clean, encodingFiber_apply]
  rfl

private theorem load_port (n : ℕ) :
    permMatrix (route n) ⬝ₘ clean J I M K = frame (address n) := by
  ext ⟨a, w, i⟩ ⟨v, j⟩
  rw [← frame_const, Matrix.mul_apply]
  simp [permMatrix, frame, route, taylorSwapAddr]

private theorem use_port (V : Fin M → J → Matrix I I ℂ) (f : Label J M K → Address J M) :
    clockQuery V K ⬝ₘ frame f = frame f ⬝ₘ Select (fun w =>
      match f w with
      | none => 1
      | some (j, l) => V j l) := by
  ext ⟨a, w, i⟩ ⟨v, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp [clockQuery, Select, frame, Fintype.sum_prod_type]
  by_cases ha : a = f v <;> by_cases hw : w = v <;> simp [ha, hw]

private def letter (V : Fin M → J → Matrix I I ℂ) (n : ℕ) (w : Label J M K) :
    Matrix I I ℂ :=
  match address n w with
  | none => 1
  | some (j, l) => V j l

/-- Route every listed position through the same clock port. The list follows
matrix product order, so the rightmost operation acts first. -/
def routeWord (J I : Type) [DecidableEq J] [DecidableEq I] (M K : ℕ) :
    List ℕ → List (AdjointStep (Work J I M K))
  | [] => []
  | n :: ns => [.gate (permMatrix (route n)), .forward, .gate (permMatrix (route n))] ++
      routeWord J I M K ns

private theorem single (V : Fin M → J → Matrix I I ℂ) (K n : ℕ) :
    let R := permMatrix (route (J := J) (I := I) (M := M) (K := K) n)
    R ⬝ₘ (clockQuery V K ⬝ₘ (R ⬝ₘ clean J I M K)) =
      clean J I M K ⬝ₘ Select (letter V n) := by
  intro R
  unfold R
  rw [load_port, use_port, ← Matrix.mul_assoc, ← load_port, ← Matrix.mul_assoc,
    permMatrix_mul_self (twice n), Matrix.one_mul]
  rfl

omit [DecidableEq I] in
private theorem select_mul (A B : J → Matrix I I ℂ) :
    Select A * Select B = Select (fun j => A j * B j) := by
  ext ⟨j, i⟩ ⟨l, k⟩
  by_cases h : j = l <;> simp [Select, Matrix.mul_apply, Fintype.sum_prod_type, h]

omit [Fintype I] [Fintype J] in
private theorem select_one :
    Select (fun _ : J => (1 : Matrix I I ℂ)) = 1 := by
  ext ⟨j, i⟩ ⟨l, k⟩
  simp [Select, Matrix.one_apply, ite_and]

/-- The evaluated word intertwines the clean embedding with the ordered product
for each label. Unused, repeated and padding positions are allowed. -/
theorem routed_product (V : Fin M → J → Matrix I I ℂ) (K : ℕ) (ns : List ℕ) :
    let cs := routeWord J I M K ns
    let A := fun w : Label J M K => (ns.map fun n =>
      match address n w with
      | none => (1 : Matrix I I ℂ)
      | some (j, l) => V j l).prod
    evaluate (clockQuery V K) cs ⬝ₘ clean J I M K = clean J I M K ⬝ₘ Select A ∧
      WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = ns.length ∧
      adjointGateCount cs = 2 * ns.length := by
  induction ns with
  | nil =>
    simp [routeWord, evaluate, select_one, WellFormedAdjointCircuit.nil,
      adjointQueryCount, adjointGateCount]
  | cons n ns ih =>
    obtain ⟨h, hw, hq, hg⟩ := ih
    let R := permMatrix (route (J := J) (I := I) (M := M) (K := K) n)
    have hr : R ∈ unitaryGroup _ ℂ := permMatrix_unitary (twice n)
    have first : WellFormedAdjointCircuit [.gate R, .forward, .gate R] := by
      simp [WellFormedAdjointCircuit.gate_cons_iff, WellFormedAdjointCircuit.forward_cons_iff,
        WellFormedAdjointCircuit.nil, hr]
    dsimp only
    rw [routeWord, evaluate_append, adjointQueryCount_append, adjointGateCount_append, hq, hg]
    refine ⟨?_, first.append hw, ?_, ?_⟩
    · rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc]
      have e : evaluate (clockQuery V K) [.gate R, .forward, .gate R] ⬝ₘ clean J I M K =
          clean J I M K ⬝ₘ Select (letter V n) := by
        simp only [evaluate, instructionMatrix, Matrix.mul_one, Matrix.mul_assoc]
        exact single V K n
      rw [e, Matrix.mul_assoc, select_mul]
      rfl
    · change 1 + ns.length = ns.length + 1
      omega
    · change 2 + 2 * ns.length = 2 * (ns.length + 1)
      omega

private theorem range_product {l : ℕ} (hl : l ≤ K) (f : Fin l → Matrix I I ℂ) :
    ((List.range K).map (fun n => if h : n < l then f ⟨n, h⟩ else 1)).prod =
      (List.ofFn f).prod := by
  let g := fun n => if h : n < l then f ⟨n, h⟩ else 1
  have first : (List.range l).map g = List.ofFn f := by
    apply List.ext_getElem
    · simp
    · intro i h h'
      simp [g, show i < l from by simpa using h]
  have rest : (List.range (K - l)).map (fun n => g (l + n)) =
      List.replicate (K - l) 1 := by simp [g]
  change ((List.range K).map g).prod = _
  have split := List.range_add (n := l) (m := K - l)
  rw [Nat.add_sub_of_le hl] at split
  rw [split, List.map_append, List.map_map, first, List.prod_append]
  simp [Function.comp_def, rest]

omit [Fintype J] [DecidableEq J] in
private theorem ordinary (V : Fin M → J → Matrix I I ℂ)
    (k : Fin (K + 1)) (x : Fin k.val → Fin M) (y : Fin k.val → J) :
    ((List.range K).map fun n => letter V n (Sum.inl ⟨k, x, y⟩)).prod =
      (List.ofFn fun i => V (timeAt x i) (y i)).prod := by
  rw [← range_product (Nat.le_of_lt_succ k.isLt) (fun i => V (timeAt x i) (y i))]
  congr 2
  funext n
  by_cases h : n < k.val <;> simp [letter, address, h]

private theorem lift_clean {A S : Type} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    (a : A) (U : Matrix S S ℂ) :
    Select (fun _ : A => U) ⬝ₘ encodingFiber a = encodingFiber a ⬝ₘ U := by
  ext ⟨b, i⟩ j
  simp [Matrix.mul_apply, Select, encodingFiber_apply]
  by_cases h : b = a <;> simp [h]

/-- The phase of a complete word, or the sign of one cancelling term. -/
def phase : Label J M K → ℂ
  | .inl w => (-Complex.I) ^ w.1.val
  | .inr b => if b then -1 else 1

/-- The time-dependent SELECT supporting all `M^k` tuples, including equal
times. Its phase is applied separately from the controlled sample oracle. -/
def selectWord (J I : Type) [DecidableEq J] [DecidableEq I] (M K : ℕ) :
    List (AdjointStep (Work J I M K)) :=
  .gate (Select fun _ : Address J M =>
    Select fun w : Label J M K => phase w • (1 : Matrix I I ℂ)) ::
    routeWord J I M K (List.range K)

omit [Fintype J] [DecidableEq J] in
private theorem phase_unitary (w : Label J M K) :
    phase w • (1 : Matrix I I ℂ) ∈ unitaryGroup I ℂ := by
  have p : phase w ∈ unitary ℂ := by
    rcases w with w | b
    · exact (unitary ℂ).pow_mem (show -Complex.I ∈ unitary ℂ by constructor <;> simp) _
    · cases b <;> constructor <;> simp [phase]
  exact Unitary.smul_mem_of_mem p (one_mem _)

/-- One SELECT uses exactly `K` clock queries, two reversible routings per
position, and one phase instruction. The port returns to blank, with the
correct action on the entire original label and system space. -/
theorem select_correct (V : Fin M → J → Matrix I I ℂ) (K : ℕ) :
    let U := fun i : Word J M K => termOperator V i.2.1 i.2.2
    let A := Sum.elim U fun b : Bool => if b then -1 else 1
    let cs := selectWord J I M K
    evaluate (clockQuery V K) cs ⬝ₘ clean J I M K = clean J I M K ⬝ₘ Select A ∧
      WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = K ∧ adjointGateCount cs = 2 * K + 1 := by
  intro U A cs
  let P := Select fun w : Label J M K => phase w • (1 : Matrix I I ℂ)
  let B := fun w : Label J M K => ((List.range K).map fun n => letter V n w).prod
  have acts : (fun w => phase w • (1 : Matrix I I ℂ) * B w) = A := by
    funext w
    rw [Matrix.smul_mul, Matrix.one_mul]
    rcases w with ⟨k, x, y⟩ | b
    · unfold B
      rw [ordinary]
      rfl
    · cases b <;> simp [A, B, phase, letter, address]
  obtain ⟨h, hw, hq, hg⟩ := routed_product V K (List.range K)
  change _ = clean J I M K ⬝ₘ Select B at h
  rw [List.length_range] at hq hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hp : Select (fun _ : Address J M => P) ⬝ₘ clean J I M K = clean J I M K ⬝ₘ P :=
      lift_clean _ P
    unfold cs selectWord
    rw [evaluate, instructionMatrix, Matrix.mul_assoc, h, ← Matrix.mul_assoc, hp, Matrix.mul_assoc]
    unfold P
    rw [select_mul, acts]
  · unfold cs selectWord
    rw [WellFormedAdjointCircuit.gate_cons_iff]
    exact ⟨select_unitary _ fun _ => select_unitary _ phase_unitary, hw⟩
  · exact hq
  · change adjointGateCount (routeWord J I M K (List.range K)) + 1 = _
    rw [hg]

/-- Prepare the ordinary word weights and two cancelling terms, independently
of the sampled unitaries. -/
def prepare (w : Fin M → J → ℝ) (τ : ℝ) (K : ℕ) :
    Matrix (Label J M K) (Label J M K) ℂ :=
  let β := fun i : Word J M K => termWeight w τ i.2.1 i.2.2
  let p := Sum.elim β fun _ : Bool => (2 - ∑ i, β i) / 2
  nonnegativePrepare (fun i => Real.sqrt (p i / 2)) (.inr false)

private theorem prepare_valid (H : ℝ → Matrix I I ℂ) (w : Fin M → J → ℝ)
    (V : Fin M → J → Matrix I I ℂ) {τ : ℝ} (K : ℕ) (ht : 0 ≤ τ) (hM : 0 < M)
    (hw : ∀ j l, 0 ≤ w j l) (hV : ∀ j l, V j l ∈ unitaryGroup I ℂ)
    (hH : ∀ j : Fin M, H (τ * j.val / M) = ∑ l, (w j l : ℂ) • V j l)
    (hs : ((∑ j, ∑ l, w j l) / M) * τ ≤ Real.log 2) :
    prepare w τ K ∈ unitaryGroup _ ℂ := by
  let β := fun i : Word J M K => termWeight w τ i.2.1 i.2.2
  let p := Sum.elim β fun _ : Bool => (2 - ∑ i, β i) / 2
  obtain ⟨ok, _, _, _, _, hi⟩ := segment_unitary_sum H w V K ht hM hw hV hH
  have mass : ∑ i, β i ≤ 2 := by
    simpa only [β, Word, Finset.sum_range, Fintype.sum_sigma, Fintype.sum_prod_type] using hi hs
  have nn : ∀ i, 0 ≤ p i := by
    rintro (i | _)
    · exact (ok _ i.2.1 i.2.2).1
    · exact div_nonneg (sub_nonneg.mpr mass) (by norm_num)
  refine nonnegativePrepare_unitary _ _ (fun _ => Real.sqrt_nonneg _) ?_
  change ∑ i, (Real.sqrt (p i / 2)) ^ 2 = 1
  simp_rw [Real.sq_sqrt (div_nonneg (nn _) (by norm_num : (0 : ℝ) ≤ 2))]
  rw [← Finset.sum_div, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [p, Sum.elim_inl, Sum.elim_inr]
  ring

/-- Prepare, route the clocked SELECT and unprepare. -/
def body (I : Type) [DecidableEq I] (w : Fin M → J → ℝ) (τ : ℝ) (K : ℕ) :
    List (AdjointStep (Work J I M K)) :=
  let B := prepare w τ K
  let P := Select (fun _ : Address J M => TensorGate B (1 : Matrix I I ℂ))
  let Q := Select (fun _ : Address J M => TensorGate Bᴴ (1 : Matrix I I ℂ))
  (AdjointStep.gate Q :: []) ++ selectWord J I M K ++ (AdjointStep.gate P :: [])

private theorem body_spec (w : Fin M → J → ℝ) (V : Fin M → J → Matrix I I ℂ)
    (τ : ℝ) (K : ℕ) (hb : prepare w τ K ∈ unitaryGroup _ ℂ) :
    let cs := body I w τ K
    evaluate (clockQuery V K) cs ⬝ₘ clean J I M K =
      clean J I M K ⬝ₘ workspace w V τ K ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = K ∧ adjointGateCount cs = 2 * K + 3 := by
  obtain ⟨h, hw, hq, hg⟩ := select_correct V K
  let B := prepare w τ K
  let P := TensorGate B (1 : Matrix I I ℂ)
  let Q := TensorGate Bᴴ (1 : Matrix I I ℂ)
  have hp : P ∈ unitaryGroup _ ℂ := tensorGate_unitary hb (one_mem _)
  have b' : Bᴴ ∈ unitaryGroup _ ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hb
  have hq' : Q ∈ unitaryGroup _ ℂ := tensorGate_unitary b' (one_mem _)
  have gate (A : Matrix (Label J M K × I) (Label J M K × I) ℂ)
      (hA : A ∈ unitaryGroup _ ℂ) :
      WellFormedAdjointCircuit [.gate (Select fun _ : Address J M => A)] := by
    simp only [WellFormedAdjointCircuit.gate_cons_iff, WellFormedAdjointCircuit.nil, and_true]
    exact select_unitary _ fun _ => hA
  dsimp only [body]
  refine ⟨?_, ((gate Q hq').append hw).append (gate P hp), ?_, ?_⟩
  · have extP : Select (fun _ : Address J M => P) ⬝ₘ clean J I M K =
        clean J I M K ⬝ₘ P := lift_clean _ P
    have extQ : Select (fun _ : Address J M => Q) ⬝ₘ clean J I M K =
        clean J I M K ⬝ₘ Q := lift_clean _ Q
    rw [evaluate_append, evaluate_append]
    simp only [evaluate, instructionMatrix, Matrix.mul_one, Matrix.mul_assoc]
    rw [extP, ← Matrix.mul_assoc _ (clean J I M K), h, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (clean J I M K), extQ, Matrix.mul_assoc]
    rfl
  · rw [adjointQueryCount_append, adjointQueryCount_append, hq]
    change 0 + K + 0 = K
    omega
  · rw [adjointGateCount_append, adjointGateCount_append, hg]
    change 1 + (2 * K + 1) + 1 = _
    omega

private theorem lifted_projection {A S : Type} [Fintype A] [DecidableEq A]
    [Fintype S] [DecidableEq S] (a : A) {P : Matrix S S ℂ} (hp : IsStarProjection P) :
    IsStarProjection (FiberEmbed a P) := by
  constructor
  · change FiberEmbed a P * FiberEmbed a P = _
    rw [fiberEmbed_mul, show P * P = P from hp.1]
  · change star (FiberEmbed a P) = _
    rw [Matrix.star_eq_conjTranspose, fiberEmbed_conjTranspose,
      ← Matrix.star_eq_conjTranspose, show star P = P from hp.2]

private theorem lifted_oaa {A S : Type} [Fintype A] [DecidableEq A]
    [Fintype S] [DecidableEq S] (a : A) (P : Matrix S S ℂ)
    {U : Matrix (A × S) (A × S) ℂ} {W : Matrix S S ℂ}
    (hu : U ∈ unitaryGroup _ ℂ) (hw : W ∈ unitaryGroup _ ℂ)
    (h : U ⬝ₘ encodingFiber a = encodingFiber a ⬝ₘ W) :
    ObliviousAmplitudeAmplification (FiberEmbed a P) U ⬝ₘ encodingFiber a =
      encodingFiber a ⬝ₘ ObliviousAmplitudeAmplification P W := by
  let E := encodingFiber (I := S) a
  have left : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff'.mp hu)
  have right : W * Wᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff.mp hw)
  have adj : Uᴴ ⬝ₘ E = E ⬝ₘ Wᴴ := by
    have e := congrArg (fun X => (Uᴴ ⬝ₘ X) ⬝ₘ Wᴴ) h
    rw [← Matrix.mul_assoc, left, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, right, Matrix.mul_one] at e
    exact e.symm
  have cleanP : FiberEmbed a P ⬝ₘ E = E ⬝ₘ P := by
    have hi : Eᴴ ⬝ₘ E = 1 := encodingFiber_isIsometry a
    rw [← encodingFiber_mul_mul_conjTranspose]
    change ((E ⬝ₘ P) ⬝ₘ Eᴴ) ⬝ₘ E = _
    rw [Matrix.mul_assoc, hi, Matrix.mul_one]
  have reflect : (1 - 2 * FiberEmbed a P) ⬝ₘ E = E ⬝ₘ (1 - 2 * P) := by
    rw [two_mul, two_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, cleanP,
      Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add]
  have mul {X Y : Matrix (A × S) (A × S) ℂ} {C D : Matrix S S ℂ}
      (ha : X ⬝ₘ E = E ⬝ₘ C) (hb : Y ⬝ₘ E = E ⬝ₘ D) :
      (X * Y) ⬝ₘ E = E ⬝ₘ (C * D) := by
    rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  rw [ObliviousAmplitudeAmplification, ObliviousAmplitudeAmplification,
    Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.neg_mul, Matrix.mul_neg]
  exact congrArg Neg.neg (mul (mul (mul (mul h reflect) adj) reflect) h)

/-- The full amplified segment, with backward queries in the middle body.
The reflection checks the prepared input label and the blank port together. -/
def amplified (I : Type) [Fintype I] [DecidableEq I] (w : Fin M → J → ℝ) (τ : ℝ) (K : ℕ) :
    List (AdjointStep (Work J I M K)) :=
  let P := FiberProjector (I := I) (.inr false : Label J M K)
  substituteAdjointCircuit (body I w τ K) (sourceDiscardOAAWord (FiberEmbed (none : Address J M) P))

/-- The actual amplified instruction stream uses two forward calls and one
inverse call per Taylor position. This split permits asymmetric oracle prices. -/
theorem direction_counts (I : Type) [Fintype I] [DecidableEq I]
    (w : Fin M → J → ℝ) (τ : ℝ) (K : ℕ) :
    let cs := amplified I w τ K
    cs.countP (fun s => match s with | .forward => true | _ => false) = 2 * K ∧
    cs.countP (fun s => match s with | .backward => true | _ => false) = K := by
  let f : AdjointStep (Work J I M K) → Bool := fun s =>
    match s with | .forward => true | _ => false
  let b : AdjointStep (Work J I M K) → Bool := fun s =>
    match s with | .backward => true | _ => false
  have reverse (l : List (AdjointStep (Work J I M K))) :
      (adjointCircuit l).countP f = l.countP b ∧
      (adjointCircuit l).countP b = l.countP f := by
    induction l with
    | nil => simp [adjointCircuit]
    | cons c l ih =>
      rw [adjointCircuit, List.countP_append, List.countP_append, ih.1, ih.2]
      cases c <;> simp [adjointInstruction, f, b]
  have directions (ns : List ℕ) :
      (routeWord J I M K ns).countP f = ns.length ∧
      (routeWord J I M K ns).countP b = 0 := by
    induction ns with
    | nil => simp [routeWord]
    | cons n ns ih =>
      rw [routeWord, List.countP_append, List.countP_append, ih.1, ih.2]
      simp [f, b, add_comm]
  have counts : (body I w τ K).countP f = K ∧ (body I w τ K).countP b = 0 := by
    obtain ⟨x, y⟩ := directions (List.range K)
    simp only [body, selectWord, List.countP_append, List.countP_cons, x, y, List.length_range]
    simp [f, b]
  change (amplified I w τ K).countP f = _ ∧ (amplified I w τ K).countP b = _
  simp only [amplified, sourceDiscardOAAWord, substituteAdjointCircuit, List.flatMap_cons,
    List.flatMap_nil, List.countP_append, (reverse _).1, (reverse _).2, counts.1, counts.2]
  simp [f, b, two_mul]

/-- The compiled segment implements the exact amplified `OrderedDiscard.workspace`
on every clean-clock input. All clock outputs remain blank. The counts
include the inverse body, both forward bodies, the reflections and the sign. -/
theorem amplified_correct (H : ℝ → Matrix I I ℂ) (w : Fin M → J → ℝ)
    (V : Fin M → J → Matrix I I ℂ) {τ : ℝ} (K : ℕ) (ht : 0 ≤ τ) (hM : 0 < M)
    (hw : ∀ j l, 0 ≤ w j l) (hV : ∀ j l, V j l ∈ unitaryGroup I ℂ)
    (hH : ∀ j : Fin M, H (τ * j.val / M) = ∑ l, (w j l : ℂ) • V j l)
    (hs : ((∑ j, ∑ l, w j l) / M) * τ ≤ Real.log 2) :
    let P := FiberProjector (I := I) (.inr false : Label J M K)
    let cs := amplified I w τ K
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 3 * K ∧
      adjointGateCount cs = 6 * K + 12 ∧
      evaluate (clockQuery V K) cs ⬝ₘ clean J I M K =
        clean J I M K ⬝ₘ ObliviousAmplitudeAmplification P (workspace w V τ K) := by
  intro P cs
  let a : Address J M := none
  let D := FiberEmbed a P
  have project : IsStarProjection D :=
    lifted_projection a (isOrthogonalProjector_fiberProjector _)
  have hb := prepare_valid H w V K ht hM hw hV hH hs
  obtain ⟨act, wf, count, cost⟩ := body_spec w V τ K hb
  have hu := wf.evaluate_unitary (clockQuery_unitary V K hV)
  have hv := (workspace_encoding H w V K ht hM hw hV hH hs).1
  obtain ⟨eq, q, g, good⟩ := substitute_adjoint_evaluate_cost (clockQuery V K)
    (body I w τ K) (sourceDiscardOAAWord D)
  obtain ⟨oa, qo, go⟩ := source_discard_oaa_semantics
    (evaluate (clockQuery V K) (body I w τ K)) D
  refine ⟨good wf (source_discard_oaa_wellFormed D project),
    q.trans (by rw [qo, count]), g.trans (by rw [go, qo, cost]; omega), ?_⟩
  change evaluate _ (substituteAdjointCircuit _ (sourceDiscardOAAWord D)) ⬝ₘ _ = _
  rw [eq, oa]
  exact lifted_oaa a P hu hv act

private theorem discard_clean {A S : Type} [Fintype A] [DecidableEq A]
    [Fintype S] [DecidableEq S] (a : A) {U : Matrix (A × S) (A × S) ℂ}
    {W : Matrix S S ℂ} (h : U ⬝ₘ encodingFiber a = encodingFiber a ⬝ₘ W)
    (X : Matrix S S ℂ) :
    ReducedState (U * FiberEmbed a X * Uᴴ) = W * X * Wᴴ := by
  have adj : (encodingFiber a)ᴴ ⬝ₘ Uᴴ = Wᴴ ⬝ₘ (encodingFiber a)ᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h
  have out : U * FiberEmbed a X * Uᴴ = FiberEmbed a (W * X * Wᴴ) := by
    rw [← encodingFiber_mul_mul_conjTranspose, ← encodingFiber_mul_mul_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [adj, ← Matrix.mul_assoc U (encodingFiber a), h, Matrix.mul_assoc]
  rw [out]
  ext i j
  simp [ReducedState, fiberEmbed_apply]

/-- Initialize both the clock port and word ancilla, execute the compiled
amplified word and trace out both registers. No outcome is selected. -/
def step (w : Fin M → J → ℝ) (V : Fin M → J → Matrix I I ℂ) (τ : ℝ) (K : ℕ)
    (ρ : Matrix I I ℂ) : Matrix I I ℂ :=
  let U := evaluate (clockQuery V K) (amplified I w τ K)
  let X := AncillaSystemOp (vecOuter (Ket (.inr false : Label J M K))) ρ
  ReducedState (ReducedState (U * FiberEmbed (none : Address J M) X * Uᴴ))

/-- In each successive segment, use its own sample oracle on a fresh port
and feed the full reduced output to the next segment. -/
def run (w : Fin r → Fin M → J → ℝ)
    (V : Fin r → Fin M → J → Matrix I I ℂ) (τ : ℝ) (K : ℕ) :
    Matrix I I ℂ → Matrix I I ℂ :=
  applyChannelList (List.ofFn fun i => step (w i) (V i) τ K)

/-- Compilation preserves the whole discarded map for every input matrix.
All counts refer to the words evaluated by `run` on the same samples.
The segment fields can be different, without differentiability or an
assumed approximation to any target evolution. -/
theorem run_eq (H : Fin r → ℝ → Matrix I I ℂ) (w : Fin r → Fin M → J → ℝ)
    (V : Fin r → Fin M → J → Matrix I I ℂ) {τ : ℝ} (K : ℕ) (ht : 0 ≤ τ) (hM : 0 < M)
    (hw : ∀ i j l, 0 ≤ w i j l) (hV : ∀ i j l, V i j l ∈ unitaryGroup I ℂ)
    (hH : ∀ i (j : Fin M), H i (τ * j.val / M) = ∑ l, (w i j l : ℂ) • V i j l)
    (hs : ∀ i, ((∑ j, ∑ l, w i j l) / M) * τ ≤ Real.log 2) :
    let cs := List.ofFn fun i => amplified I (w i) τ K
    run w V τ K = simulate w V τ K ∧
      (∀ c ∈ cs, WellFormedAdjointCircuit c) ∧
      (cs.map adjointQueryCount).sum = 3 * r * K ∧
      (cs.map adjointGateCount).sum = r * (6 * K + 12) := by
  intro cs
  have result (i) := amplified_correct (H i) (w i) (V i) K ht hM
    (hw i) (hV i) (hH i) (hs i)
  have step_eq (i) : step (w i) (V i) τ K =
      ResetDiscardStepCorrected (workspace (w i) (V i) τ K) (.inr false) := by
    funext ρ
    have same := discard_clean (none : Address J M) (result i).2.2.2
      (AncillaSystemOp (vecOuter (Ket (.inr false : Label J M K))) ρ)
    exact congrArg ReducedState same
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [run, simulate, step_eq]
  · intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact (result i).1
  · unfold cs
    rw [List.map_ofFn]
    have count : (adjointQueryCount ∘ fun i => amplified I (w i) τ K) =
        fun _ : Fin r => 3 * K := funext fun i => (result i).2.1
    rw [count, List.ofFn_const, List.sum_replicate, smul_eq_mul]
    ring
  · unfold cs
    rw [List.map_ofFn]
    have count : (adjointGateCount ∘ fun i => amplified I (w i) τ K) =
        fun _ : Fin r => 6 * K + 12 := funext fun i => (result i).2.2.1
    rw [count, List.ofFn_const, List.sum_replicate, smul_eq_mul]

open scoped Matrix.Norms.L2Operator in
/-- Use the complete clocked execution of Eq. (28) to approximate the exact
time-ordered evolution. The derivative bound and the accuracy target choose
the mesh and degree. The supplied sample decomposition fixes the actual
matrix word at each segment. The trace-norm guarantee and the total forward
and inverse queries are for this same execution. -/
theorem clocked_simulation (H : ℝ → Matrix I I ℂ) {t Λ L ε : ℝ}
    (ht : 0 ≤ t) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (he : 0 < ε)
    (hb : ∀ u ∈ Set.Icc 0 t, (H u).IsHermitian ∧ ‖H u‖ ≤ Λ)
    (hd : DifferentiableOn ℝ H (Set.Icc 0 t))
    (hl : ∀ u ∈ Set.Icc 0 t, ‖derivWithin H (Set.Icc 0 t) u‖ ≤ L) :
    let r := max 1 ⌈Λ * t / Real.log 2⌉₊
    let τ := t / r
    let δ := min 1 (ε / (124 * r))
    let M := ⌈(2 * Λ ^ 2 + L) * τ ^ 2 / (δ / 2)⌉₊ + 1
    let K := factorialTaylorCutoff (Nat.clog 2 ⌈4 / δ⌉₊)
    let U := orderedEvolution (fun u => Complex.I • H u) 0 t
    ∀ (w : Fin r → Fin M → J → ℝ) (V : Fin r → Fin M → J → Matrix I I ℂ),
      (∀ i j l, 0 ≤ w i j l) →
      (∀ i j l, V i j l ∈ unitaryGroup I ℂ) →
      (∀ (i : Fin r) (j : Fin M),
        H (i.val * t / r + τ * j.val / M) = ∑ l, (w i j l : ℂ) • V i j l) →
      (∀ i, ((∑ j, ∑ l, w i j l) / M) * τ ≤ Real.log 2) →
      let cs := List.ofFn fun i => amplified I (w i) τ K
      (∀ c ∈ cs, WellFormedAdjointCircuit c) ∧
      (cs.map adjointQueryCount).sum = 3 * r * K ∧
      (cs.map adjointGateCount).sum = r * (6 * K + 12) ∧
      ∀ ρ : Matrix I I ℂ, ρ.PosSemidef → ρ.trace = 1 →
        let σ := run w V τ K ρ
        σ.PosSemidef ∧ σ.trace = 1 ∧ (σ - U * ρ * Uᴴ).traceNorm ≤ ε := by
  intro r τ δ M K U w V hw hV hH hs cs
  have hτ : 0 ≤ τ := div_nonneg ht (Nat.cast_nonneg _)
  have hM : 0 < M := Nat.succ_pos _
  obtain ⟨eq, wf, q, g⟩ := run_eq (fun (i : Fin r) u => H (i.val * t / r + u))
    w V K hτ hM hw hV hH hs
  refine ⟨wf, q, g, ?_⟩
  rw [eq]
  exact simulation_error H ht hΛ hL he hb hd hl w V hw hV hH hs

end Qatlib.Papers.TruncTaylor14.TimeDependent.ClockAccess
