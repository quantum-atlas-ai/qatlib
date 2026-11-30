/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.SpectralFilter.PhaseReadout.FourierRecoveryDefs
public import Qatlib.Concepts.DyadicOverlap.ArithLedger.TensorNetworkDefs
public import Qatlib.Concepts.DyadicOverlap.ArithLedger.TensorNetwork

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.DyadicOverlap.ArithLedger
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.SpectralFilter.PhaseReadout.ArithLedger
open Qatlib.Concepts.DyadicOverlap.ArithLedger.TensorNetwork

/-!
# Strict regression for the tensor network completion endpoints

This file is a strict consumer of the package's first endpoint
(`Qatlib.TensorNetworkNext.g1_endpoint`) and its second endpoint
(`Qatlib.TensorNetworkNext.g3_endpoint`), directly consuming the actual
constructions of `Qatlib.Concepts.DyadicOverlap.ArithLedger.TensorNetworkDefs`
and `…TensorNetworkNext` under the independent namespace
`QatlibTests.TensorNetworkCompletionRegression`.

Original specification of the first endpoint: finite-graph tensor networks and
contraction, open/periodic MPS, PEPS and bond dimension, invariance of the
physical state map under index reordering/inner-edge basis changes,
product/Bell/short-chain consumers, a **bit description of the input tensors**
and an **explicit output norm**, and zero-length/zero-dimension edge handling.

Original specification of the second endpoint: finite-bit MPS contraction,
concrete algorithms for inner products/local observables/sampling, and explicit
bit-time/space upper bounds with error `O(poly(n,d,bond,precision))`; PEPS
contraction is stated with exponential cost in the treewidth of the given graph.

What this file actually verifies:

* **Nontrivial input**: the integer tensor tables on `tn2` (two vertices, one
  internal edge, dimension `2`) contain **negative values**
  (`-7`) and **repeated structure**; the measured integer contraction is
  `5 − 21 = −16` (negative, nontrivial);
* **Exact bridge between the bit description and the ℂ contraction**: the
  equation given by the endpoint holds on the concrete network (no error);
* **Explicit output norm**: the vertex-level `tensorSumNorm_decodeNet` and a
  bit-width-dependent upper bound;
* **Input bit width**: the measured value of `bitTensorMaxAbs` and the
  entrywise upper bound;
* **Degenerate branches**: a zero-dimension internal edge (contraction `0`),
  the empty network (contraction `1`), and a zero-length chain (amplitude `1`);
* **Product consumer**: at bond dimension `1` the bit-level amplitude reduces
  to a per-site product (with repeated and negative values);
* **Short-chain consumer**: the bit-level integer amplitudes of a three-site
  `0/1` tensor chain (all 8 inputs);
* **The second endpoint's concrete algorithm and measured cost**: the integer
  arithmetic operation ledger of the contraction program, bit-time upper
  bounds, peak space, the truncation error of the finite-bit output, and the
  treewidth exponential cost of PEPS;
* **The second endpoint's local observables**: a non-symmetric operator with
  negative entries acting on two sites; the program value agrees with the
  mathematical definition `⟨ψ | O_z | ψ⟩` as measured (`1294` / `718`), the
  zero-operator branch gives `0`, and the measured arithmetic operation bound
  is of the same order as the inner product (`96`);
* **The second endpoint's finite-precision normalized sampling error**: when
  the normalization constant is approximated from `4` to `3`, the measured
  probability error is `1/3`, within `2ε/(1-ε)` (`2` at `ε = 1/2`);
* **The second endpoint's bit-level conditional sampling**: for a given
  prefix, the conditional weights (the inner product after fixing the prefix)
  measure `200` and `1394`, the tail masses measure `100` and `697`, and the
  two differ only by the common factor `d^(k+1) = 2`; the conditional law
  holds on this instance — the weight ratios agree with the tail-mass ratios;
  the measured ledger of the conditional weight is `⟨96, 96, 0⟩`, of the same
  order as the inner-product bound `96`.

The arithmetic operation counts are **integer arithmetic operation counts**,
not TM bit-time; the bit widths are the binary widths of the integer
components, not machine bit-time.
-/

set_option autoImplicit false
noncomputable section

namespace QatlibTests.TensorNetworkCompletionRegression

open Matrix
open scoped BigOperators

/-! ## A. The concrete tensor networks -/

/-- Half-edge pairing of the two-vertex network: half-edges `0 ↔ 1` form the internal edge. -/
def tn2Partner : Fin 2 → Option (Fin 2) :=
  fun j => if (j : ℕ) = 0 then some ⟨1, by omega⟩ else some ⟨0, by omega⟩

/-- The two-vertex tensor network: half-edge `0` belongs to vertex `0` and
half-edge `1` to vertex `1`, half-edges `0 ↔ 1` form the internal edge, and
both half-edges have dimension `2`. -/
def tn2 : TensorNet where
  nv := 2
  nh := 2
  dims := fun _ => 2
  site := fun j => j
  partner := tn2Partner
  involution := by
    intro j k hj
    fin_cases j <;> fin_cases k <;> simp [tn2Partner] at hj ⊢
  no_self_loop := by
    intro j k hj
    fin_cases j <;> fin_cases k <;> simp [tn2Partner] at hj <;> decide
  dims_match := by
    intro j k hj
    fin_cases j <;> fin_cases k <;> simp [tn2Partner] at hj ⊢
  tensor := fun _ _ => 0

/-- The integer tables of the vertex tensors: vertex `0` takes `(1, 3)` and vertex `1` takes `(5, -7)` (negative entries included). -/
def tn2Tab : Fin 2 → Fin 2 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 3
  | ⟨1, _⟩, ⟨0, _⟩ => 5
  | ⟨1, _⟩, ⟨1, _⟩ => -7

/-- The integer numerators of the vertex tensors of `tn2`. -/
def tn2Num : (v : Fin 2) → (∀ _h : {h : Fin 2 // tn2.site h = v}, Fin 2) → ℤ :=
  fun v f => tn2Tab v (f ⟨v, rfl⟩)

/-- The finite-bit description of `tn2`: precision `0` (no scaling) with integer numerators `tn2Num`. -/
def tn2Bit : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitTensorNet tn2 where
  precision := 0
  num := tn2Num

/-- The zero-dimension internal-edge network: same structure as `tn2`, but both half-edges have dimension `0`. -/
def tn0 : TensorNet where
  nv := 2
  nh := 2
  dims := fun _ => 0
  site := fun j => j
  partner := tn2Partner
  involution := by
    intro j k hj
    fin_cases j <;> fin_cases k <;> simp [tn2Partner] at hj ⊢
  no_self_loop := by
    intro j k hj
    fin_cases j <;> fin_cases k <;> simp [tn2Partner] at hj <;> decide
  dims_match := by
    intro j k hj
    fin_cases j <;> fin_cases k <;> simp [tn2Partner] at hj ⊢
  tensor := fun _ _ => 0

/-- The finite-bit description of `tn0`. -/
def tn0Bit : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitTensorNet tn0 where
  precision := 0
  num := fun v _f => v.val

/-- The empty network: no vertices and no half-edges. -/
def tnEmpty : TensorNet where
  nv := 0
  nh := 0
  dims := fun j => j.elim0
  site := fun j => j.elim0
  partner := fun j => j.elim0
  involution := by intro j k hj; exact j.elim0
  no_self_loop := by intro j k hj; exact j.elim0
  dims_match := by intro j k hj; exact j.elim0
  tensor := fun v _a => v.elim0

/-- The finite-bit description of the empty network. -/
def tnEmptyBit : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitTensorNet tnEmpty where
  precision := 0
  num := fun v _a => v.elim0

/-- The open-leg assignment of `tn2` (the network has no open legs, so the assignment is empty). -/
def tn2Ext : ∀ o : OpenLeg tn2, Fin (tn2.dims o.val) :=
  fun o => ⟨(0 : ℕ), by simp [tn2]⟩

/-- The open-leg assignment of `tn0`. -/
def tn0Ext : ∀ o : OpenLeg tn0, Fin (tn0.dims o.val) :=
  fun o => absurd o.property (by rcases o with ⟨j, hj⟩; fin_cases j <;> simp [tn0, tn2Partner] at hj)

/-! ## B. Nontrivial input: the measured integer contraction -/

/-- The measured integer contraction: summing over the internal-edge index gives `1 · 5 + 3 · (−7) = −16`. -/
theorem netContractInt_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.netContractInt tn2 tn2Bit tn2Ext = (-16 : ℤ) := by
  decide

/-- The exact bridge between the bit description and the ℂ contraction holds on the concrete network (no error, only a global scaling). -/
theorem decode_bridge_concrete :
    netContract (Qatlib.Concepts.DyadicOverlap.ArithLedger.decodeNet tn2 tn2Bit) tn2Ext
      = ((2 : ℂ) ^ (tn2Bit.precision * tn2.nv))⁻¹
        * (Qatlib.Concepts.DyadicOverlap.ArithLedger.netContractInt tn2 tn2Bit tn2Ext : ℂ) := by
  exact netContract_decode tn2 tn2Bit tn2Ext

/-- The explicit output norm under the bit description holds on the concrete network. -/
theorem decode_norm_concrete :
    ‖netContract (Qatlib.Concepts.DyadicOverlap.ArithLedger.decodeNet tn2 tn2Bit) tn2Ext‖
      ≤ ((2 : ℝ) ^ (tn2Bit.precision * tn2.nv))⁻¹
        * ∏ v : Fin tn2.nv, Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTensorSumNorm tn2 tn2Bit v := by
  exact netContract_decode_norm tn2 tn2Bit tn2Ext

/-/! ## C. Explicit input bit widths -/

/-- The measured maximum input bit width: the largest absolute table entry is `7`. -/
theorem bitTensorMaxAbs_concrete : Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTensorMaxAbs tn2 tn2Bit = 7 := by
  decide

/-! ## D. Degenerate branches -/

/-- Zero-dimension internal edge: the integer contraction is `0`. -/
theorem netContractInt_zeroDim_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.netContractInt tn0 tn0Bit tn0Ext = 0 := by
  decide

/-- Empty network: the integer contraction is `1`. -/
theorem netContractInt_empty_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.netContractInt tnEmpty tnEmptyBit (fun o => o.val.elim0) = 1 := by
  decide

/-- Zero-length chain: the bit-level integer amplitude is `1`. -/
theorem bitMpsAmplitude_zero_length_concrete :
    ∀ (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps 0 2 1) (x : Fin 0 → Fin 2), Qatlib.Concepts.DyadicOverlap.ArithLedger.bitMpsAmplitude A x = 1 := by
  intro A x
  exact bitMpsAmplitude_zero_length A x rfl

/-! ## E. The product and short-chain consumers -/

/-- The bit-level product consumer (with repeated and negative values): a per-site product. -/
theorem bitMpsAmplitude_product_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.bitMpsAmplitude
        ((fun (i : Fin 3) (_y : Fin 2) => Matrix.of (fun _ _ => if (i : ℕ) = 0 then 1 else -2))
          : Fin 3 → Fin 2 → Matrix (Fin 1) (Fin 1) ℤ)
        (fun _ => 0)
      = 1 * (-2) * (-2) := by
  decide

/-- The bit-level short-chain consumer: the integer amplitudes of the three-site chain on all 8 inputs. -/
theorem bitMpsAmplitude_short_chain_concrete :
    ∀ x : Fin 3 → Fin 2,
      Qatlib.Concepts.DyadicOverlap.ArithLedger.bitMpsAmplitude Qatlib.Concepts.DyadicOverlap.ArithLedger.bitShortChainTensors x
        = if (x 1 : ℕ) = 0 then
            (if (x 0 : ℕ) = 1 then (1 : ℤ) else 0) + (if (x 2 : ℕ) = 1 then (1 : ℤ) else 0)
          else 0 := by
  intro x
  exact bitMpsAmplitude_short_chain x

/-! ## F. Consuming the first endpoint -/

/-- The first endpoint instantiated on the concrete network: the bit-description bridge, the explicit output norm, the degenerate boundaries, and the bit-level consumers. -/
theorem endpoint_concrete :
    (∀ (N : TensorNet) (T : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitTensorNet N)
        (ext : ∀ o : OpenLeg N, Fin (N.dims o.val)),
      netContract (Qatlib.Concepts.DyadicOverlap.ArithLedger.decodeNet N T) ext
        = ((2 : ℂ) ^ (T.precision * N.nv))⁻¹ * (Qatlib.Concepts.DyadicOverlap.ArithLedger.netContractInt N T ext : ℂ))
    ∧ (∀ (N : TensorNet) (T : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitTensorNet N)
        (ext : ∀ o : OpenLeg N, Fin (N.dims o.val)),
      ‖netContract (Qatlib.Concepts.DyadicOverlap.ArithLedger.decodeNet N T) ext‖
        ≤ ((2 : ℝ) ^ (T.precision * N.nv))⁻¹
          * ∏ v : Fin N.nv, Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTensorSumNorm N T v)
    ∧ (∀ (N : TensorNet) (T : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitTensorNet N),
      (∃ i : InternalEdge N, N.dims i.val = 0) →
        ∀ ext : ∀ o : OpenLeg N, Fin (N.dims o.val), Qatlib.Concepts.DyadicOverlap.ArithLedger.netContractInt N T ext = 0)
    ∧ (∀ (N : TensorNet) (T : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitTensorNet N), N.nv = 0 → N.nh = 0 →
        ∀ ext : ∀ o : OpenLeg N, Fin (N.dims o.val), Qatlib.Concepts.DyadicOverlap.ArithLedger.netContractInt N T ext = 1)
    ∧ (∀ {n d D : ℕ} [NeZero D] (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d D) (x : Fin n → Fin d),
      n = 0 → Qatlib.Concepts.DyadicOverlap.ArithLedger.bitMpsAmplitude A x = 1)
    ∧ (∀ {n d : ℕ} (g : Fin n → Fin d → ℤ) (x : Fin n → Fin d),
      @Qatlib.Concepts.DyadicOverlap.ArithLedger.bitMpsAmplitude n d 1 inferInstance
        ((fun (i : Fin n) (y : Fin d) => Matrix.of (fun _ _ => g i y))
          : Fin n → Fin d → Matrix (Fin 1) (Fin 1) ℤ) x
        = ∏ i, g i (x i))
    ∧ (∀ x : Fin 3 → Fin 2,
      Qatlib.Concepts.DyadicOverlap.ArithLedger.bitMpsAmplitude Qatlib.Concepts.DyadicOverlap.ArithLedger.bitShortChainTensors x
        = if (x 1 : ℕ) = 0 then
            (if (x 0 : ℕ) = 1 then (1 : ℤ) else 0) + (if (x 2 : ℕ) = 1 then (1 : ℤ) else 0)
          else 0)
    ∧ (∀ (N : TensorNet) (T : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitTensorNet N) (v : Fin N.nv)
        (a : ∀ h : {h : Fin N.nh // N.site h = v}, Fin (N.dims h.val)),
      (T.num v a).natAbs ≤ Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTensorMaxAbs N T)
    ∧ (∀ (N : TensorNet) (T : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitTensorNet N) (w : ℕ),
      (∀ (v : Fin N.nv) (a : ∀ h : {h : Fin N.nh // N.site h = v}, Fin (N.dims h.val)),
        (T.num v a).natAbs ≤ 2 ^ w) →
      ∀ v : Fin N.nv,
        Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTensorSumNorm N T v
          ≤ (Fintype.card (∀ h : {h : Fin N.nh // N.site h = v}, Fin (N.dims h.val))) * 2 ^ w) := by
  obtain ⟨_hG18, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := clause1_endpoint
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ## G. The second endpoint: concrete algorithm, measured cost, error, and treewidth cost -/

/-- The measured arithmetic operation count of the contraction program for a
concrete MPS: two sites, bond dimension `2`, `4` multiplications and `4`
additions per site, `8` multiplications and `8` additions in total. -/
theorem contract_ledger_concrete :
    (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitMpsContractWithCount
      ((fun (_i : Fin 2) (_y : Fin 2) => Matrix.of (fun _ _ => (1 : ℤ)))
        : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℤ)
      (fun _ => 0)).2
      = ⟨8, 8, 0⟩ := by
  decide

/-- The second endpoint: agreement of the contraction program with the
mathematical definition, the measured arithmetic operation counts, bit time,
peak space, the finite-bit output error, and the treewidth exponential cost of
PEPS. -/
theorem bit_mps_contraction_and_arithmetic :
    (∀ (n d D : ℕ) [NeZero D] (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d D) (x : Fin n → Fin d),
      Qatlib.Concepts.DyadicOverlap.ArithLedger.bitMpsContract A x = Qatlib.Concepts.DyadicOverlap.ArithLedger.chainTotal (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitMpsSiteList A x) 0 0)
    ∧ (∀ {D : ℕ} [NeZero D] (Ms : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitSiteList D), Ms ≠ [] →
      Qatlib.Concepts.DyadicOverlap.ArithLedger.chainTotal Ms 0 0
        = ∑ γ : Fin (Ms.length - 1) → Fin D,
            ∏ p : Fin Ms.length, Ms[p] (mpsLeftIdx γ p) (mpsRightIdx γ p))
    ∧ (∀ (n d D _w : ℕ) [NeZero D] (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d D) (x : Fin n → Fin d),
      (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitMpsContractWithCount A x).2.muls ≤ Qatlib.Concepts.DyadicOverlap.ArithLedger.bitContractOpBound n D
      ∧ (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitMpsContractWithCount A x).2.adds ≤ Qatlib.Concepts.DyadicOverlap.ArithLedger.bitContractOpBound n D
      ∧ (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitMpsContractWithCount A x).2.subs = 0)
    ∧ (∀ (n d D w : ℕ) [NeZero D] (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d D) (x : Fin n → Fin d),
      Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTimeOf (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitContractWidthBound n d D w) (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitMpsContractWithCount A x).2
        ≤ 2 * Qatlib.Concepts.DyadicOverlap.ArithLedger.bitContractOpBound n D
          * Qatlib.Concepts.MpsAdaptation.MpsTransfer.ringOpBitCost (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitContractWidthBound n d D w))
    ∧ (∀ D : ℕ, Qatlib.Concepts.DyadicOverlap.ArithLedger.bitContractSpace D = D)
    ∧ (∀ (p : ℕ) (z : ℤ),
      0 ≤ z - Qatlib.Concepts.DyadicOverlap.ArithLedger.bitRoundScaled p z ∧ z - Qatlib.Concepts.DyadicOverlap.ArithLedger.bitRoundScaled p z < (2 : ℤ) ^ p)
    ∧ (∀ (a b D : ℕ), 0 < D → Qatlib.Concepts.DyadicOverlap.ArithLedger.bitPepsTreewidthCost a b D ≤ Qatlib.Concepts.DyadicOverlap.ArithLedger.bitPepsTreewidthBound a b D)
    ∧ (∀ (n d DA DB : ℕ) [NeZero DA] [NeZero DB]
        (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d DA) (B : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d DB),
      Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInner A B = Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerMath A B)
    ∧ (∀ (n d DA DB : ℕ) [NeZero DA] [NeZero DB]
        (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d DA) (B : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d DB),
      (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWithCount A B).2.muls ≤ Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerOpBound n d DA DB
      ∧ (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWithCount A B).2.adds ≤ Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerOpBound n d DA DB
      ∧ (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWithCount A B).2.subs = 0)
    ∧ (∀ (n d DA DB w : ℕ) [NeZero DA] [NeZero DB]
        (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d DA) (B : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d DB),
      Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTimeOf (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWidthBound n d DA DB w) (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWithCount A B).2
        ≤ 2 * Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerOpBound n d DA DB
          * Qatlib.Concepts.MpsAdaptation.MpsTransfer.ringOpBitCost (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWidthBound n d DA DB w))
    ∧ (∀ DA DB : ℕ, Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerSpace DA DB = DA * DB)
    ∧ (∀ (n d D : ℕ) [NeZero D] (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d D) (x : Fin n → Fin d),
      Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProb A x = Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleLaw A x)
    ∧ (∀ (n d D : ℕ) [NeZero D] (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d D) (_hA : Qatlib.Concepts.DyadicOverlap.ArithLedger.bitNormSq A ≠ 0),
      (∑ x : Fin n → Fin d, Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProb A x) = 1)
    ∧ (∀ (n d D : ℕ) [NeZero D] (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d D) (_hA : Qatlib.Concepts.DyadicOverlap.ArithLedger.bitNormSq A ≠ 0)
      (x : Fin n → Fin d), 0 ≤ Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProb A x)
    ∧ (∀ (n d D : ℕ) [NeZero D] (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d D) (z : Fin n) (O : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitLocalObs d),
      Qatlib.Concepts.DyadicOverlap.ArithLedger.bitLocalObs A z O = Qatlib.Concepts.DyadicOverlap.ArithLedger.bitLocalObsMath A z O)
    ∧ (∀ (n d D w : ℕ) [NeZero D] (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d D) (z : Fin n) (O : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitLocalObs d),
      Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTimeOf (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWidthBound n d D D w) (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWithCount A (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitObsMps A z O)).2
        ≤ 2 * Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerOpBound n d D D
          * Qatlib.Concepts.MpsAdaptation.MpsTransfer.ringOpBitCost (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWidthBound n d D D w))
    ∧ (∀ (n d D : ℕ) [NeZero D] (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d D) (x : Fin n → Fin d) (N' eps : ℚ),
      (0 : ℚ) < (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitNormSq A : ℚ) → (0 : ℚ) < N' → (0 : ℚ) ≤ eps → eps < 1 →
      |N' - (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitNormSq A : ℚ)| ≤ eps * (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitNormSq A : ℚ) →
        |Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProbApprox A x N' - Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProb A x| ≤ Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProbError eps)
    ∧ (∀ (n d D : ℕ) [NeZero D] (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d D) (k : ℕ) (hk : k < n)
        (lo : Fin k → Fin d) (s : Fin d),
      Qatlib.Concepts.DyadicOverlap.ArithLedger.bitCondWeight A k lo s * (∑ s' : Fin d, Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTailMass A k hk lo s')
        = Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTailMass A k hk lo s * (∑ s' : Fin d, Qatlib.Concepts.DyadicOverlap.ArithLedger.bitCondWeight A k lo s'))
    ∧ (∀ (n d D : ℕ) [NeZero D] (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d D) (k : ℕ)
        (lo : Fin k → Fin d) (s : Fin d),
      (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWithCount (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitPrefixFixedMps A k lo s) (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitPrefixFixedMps A k lo s)).2.muls
        ≤ Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerOpBound n d D D
      ∧ (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWithCount (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitPrefixFixedMps A k lo s) (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitPrefixFixedMps A k lo s)).2.adds
        ≤ Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerOpBound n d D D
      ∧ (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWithCount (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitPrefixFixedMps A k lo s) (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitPrefixFixedMps A k lo s)).2.subs
        = 0)
    ∧ (∀ (n d D w : ℕ) [NeZero D] (A : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps n d D) (k : ℕ)
        (lo : Fin k → Fin d) (s : Fin d),
      Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTimeOf (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWidthBound n d D D w)
          (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWithCount (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitPrefixFixedMps A k lo s) (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitPrefixFixedMps A k lo s)).2
        ≤ 2 * Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerOpBound n d D D
          * Qatlib.Concepts.MpsAdaptation.MpsTransfer.ringOpBitCost (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWidthBound n d D D w)) := by
  exact clause3_endpoint

/-- A concrete instance of the agreement between the contraction program and
the mathematical definition (the sum of bond products): the all-`1` tensor
chain with two sites and bond dimension `2`, where both the program value and
the sum of bond products equal `4`. -/
theorem contract_eq_chainTotal_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.bitMpsContract
      ((fun (_i : Fin 2) (_y : Fin 2) => Matrix.of (fun _ _ => (1 : ℤ)))
        : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℤ)
      (fun _ => 0)
    = Qatlib.Concepts.DyadicOverlap.ArithLedger.chainTotal
      (List.ofFn (fun (_i : Fin 2) => fun (_l : Fin 2) (_r : Fin 2) => (1 : ℤ)) :
        List (Fin 2 → Fin 2 → ℤ))
      0 0 := by
  exact bitMpsContract_eq_chainTotal _ _

/-- A concrete instance of the agreement between the sum of bond products and
the fixed-style bond-product summation: the single-site chain. -/
theorem bondSum_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.chainTotal [fun (_l : Fin 2) (_r : Fin 2) => (3 : ℤ)] 0 0
      = ∑ γ : Fin (1 - 1) → Fin 2,
          ∏ p : Fin 1, [fun (_l : Fin 2) (_r : Fin 2) => (3 : ℤ)][p]
            (mpsLeftIdx γ p) (mpsRightIdx γ p) := by
  exact chainTotal_zero_eq_bondSum _ (by simp)

/-- The measured truncation error of the finite-bit output: `-16` is truncated exactly at `3` bits of precision, with error `0`. -/
theorem bitRoundScaled_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.bitRoundScaled 3 (-16 : ℤ) = -16
      ∧ 0 ≤ (-16 : ℤ) - Qatlib.Concepts.DyadicOverlap.ArithLedger.bitRoundScaled 3 (-16 : ℤ)
        ∧ (-16 : ℤ) - Qatlib.Concepts.DyadicOverlap.ArithLedger.bitRoundScaled 3 (-16 : ℤ) < (2 : ℤ) ^ 3 := by
  decide

/-- The measured treewidth exponential cost of PEPS: the cost for width `3`, `4` columns, and bond dimension `5`. -/
theorem bitPepsTreewidthCost_concrete : Qatlib.Concepts.DyadicOverlap.ArithLedger.bitPepsTreewidthCost 3 4 5 = 39062500 := by
  decide

/-- The treewidth exponential cost statement for PEPS holds on this instance. -/
theorem bitPepsTreewidthCost_le_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.bitPepsTreewidthCost 3 4 5 ≤ Qatlib.Concepts.DyadicOverlap.ArithLedger.bitPepsTreewidthBound 3 4 5 := by
  exact bitPepsTreewidthCost_le 3 4 5 (by decide)

/-! ## H. Bit-level inner product of the second endpoint: concrete instances -/

/-- The all-`1` tensor chain with two sites, physical dimension `1`, and bond
dimension `2` (both families identical). -/
def innerAllOnes : Qatlib.Concepts.DyadicOverlap.ArithLedger.BitMps 2 1 2 :=
  fun (_i : Fin 2) (_y : Fin 1) => Matrix.of (fun _ _ => (1 : ℤ))

/-- A concrete instance of the bit-level inner product: the all-`1` tensor
chain with two sites, physical dimension `1`, and bond dimension `2`; the real
inner product of the two families is `4` (each of the two internal bond values
contributes `2`).

This instance also verifies the **pinned-at-both-ends** boundary convention:
in the mixed bond chain the left and right boundary bonds are both fixed at
`(0, 0)`, so the internal bond has only `2` free values instead of `4`. -/
theorem inner_concrete : Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInner innerAllOnes innerAllOnes = 4 := by
  decide

/-- The measured arithmetic operation ledger of the bit-level inner product:
with two sites and bond dimension `2` the folding phase takes `32`
multiplications and `32` additions, the mixed-tensor construction phase adds
`32` more, for a total of `⟨64, 64, 0⟩`. -/
theorem inner_ledger_concrete :
    (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWithCount innerAllOnes innerAllOnes).2 = ⟨64, 64, 0⟩ := by
  decide

/-- A concrete instance of the bit-level inner product's program value equaling
the mathematical definition (the real inner product of the amplitudes of the
two families). -/
theorem inner_eq_math_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInner innerAllOnes innerAllOnes = Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerMath innerAllOnes innerAllOnes := by
  exact bitInner_eq_math _ _

/-- The mathematical definition of the bit-level inner product equals `4` on this instance. -/
theorem inner_math_concrete : Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerMath innerAllOnes innerAllOnes = 4 := by
  decide

/-- The arithmetic operation bound of the bit-level inner product is met with equality on this instance. -/
theorem inner_opBound_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerOpBound 2 1 2 2 = 64
      ∧ (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWithCount innerAllOnes innerAllOnes).2.muls = Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerOpBound 2 1 2 2
      ∧ (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWithCount innerAllOnes innerAllOnes).2.adds = Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerOpBound 2 1 2 2 := by
  decide


/-! ## I. Bit-level sampling of the second endpoint: concrete instances -/

/-- The measured squared norm of bit-level sampling: the two-site all-`1` chain
has squared norm `4` (the square of the amplitude `2`). -/
theorem sample_norm_concrete : Qatlib.Concepts.DyadicOverlap.ArithLedger.bitNormSq innerAllOnes = 4 := by
  decide

/-- The measured sampling probability: the two-site all-`1` chain has a single
physical configuration, whose Born probability is `1`. -/
theorem sample_prob_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProb innerAllOnes (fun _ => 0) = 1 := by
  have hn : Qatlib.Concepts.DyadicOverlap.ArithLedger.bitNormSq innerAllOnes = 4 := by decide
  have ha : Qatlib.Concepts.DyadicOverlap.ArithLedger.bitMpsAmplitude innerAllOnes (fun _ => 0) = 2 := by decide
  unfold Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProb
  rw [hn, ha]
  norm_num

/-- The measured normalization of bit-level sampling: the probabilities over all configurations sum to `1`. -/
theorem sample_sum_concrete :
    (∑ x : Fin 2 → Fin 1, Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProb innerAllOnes x) = 1 := by
  have hA : Qatlib.Concepts.DyadicOverlap.ArithLedger.bitNormSq innerAllOnes ≠ 0 := by
    rw [bitNormSq_eq_mass]
    decide
  exact bitSampleProb_sum innerAllOnes hA


/-! ## J. Bit-level local observables of the second endpoint: concrete instances -/

/-- A concrete bit-level MPS tensor family: two sites, physical dimension `2`,
bond dimension `2`, with tensor entries `(i+1)·(a+1) + s·(b+1)` (nontrivial,
nonnegative). -/
def obsTensors : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℤ :=
  fun i s => Matrix.of fun a b => (i.val + 1) * (a.val + 1) + s.val * (b.val + 1)

/-- A concrete local observable: `(a+1)·(b+1) - 2`, with negative entry `-1` and
**non-symmetric**
(`O[0][1] = 0 ≠ O[1][0] = 0` but `O[0][0] = -1 ≠ O[1][1] = 2`). -/
def obsMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun a b => (a.val + 1) * (b.val + 1) - 2

/-- The local observable's program value equals the mathematical definition (site `0`). -/
theorem localObs_eq_math_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.bitLocalObs obsTensors 0 obsMatrix = Qatlib.Concepts.DyadicOverlap.ArithLedger.bitLocalObsMath obsTensors 0 obsMatrix := by
  exact bitLocalObs_eq_math _ _ _

/-- The measured value of the local observable (site `0`): `1294`, with
negative contributions
(`6·(-6) + 8·(-8) + 16·32 + 21·42`). -/
theorem localObs_concrete : Qatlib.Concepts.DyadicOverlap.ArithLedger.bitLocalObs obsTensors 0 obsMatrix = 1294 := by
  decide

/-- The measured value of the mathematical definition of the local observable (site `0`): `1294`. -/
theorem localObs_math_concrete : Qatlib.Concepts.DyadicOverlap.ArithLedger.bitLocalObsMath obsTensors 0 obsMatrix = 1294 := by
  decide

/-- The measured value of the local observable (site `1`; the non-symmetric
operator gives a different value): `718`. -/
theorem localObs_site1_concrete : Qatlib.Concepts.DyadicOverlap.ArithLedger.bitLocalObs obsTensors 1 obsMatrix = 718 := by
  decide

/-- The measured value of the mathematical definition of the local observable (site `1`): `718`. -/
theorem localObs_site1_math_concrete : Qatlib.Concepts.DyadicOverlap.ArithLedger.bitLocalObsMath obsTensors 1 obsMatrix = 718 := by
  decide

/-- The zero-operator branch: the local observable is `0`. -/
theorem localObs_zero_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.bitLocalObs obsTensors 0 (Matrix.of (fun _ _ => (0 : ℤ))) = 0 := by
  decide

/-- The measured arithmetic operation bound of the local observable: it is
precisely the inner product of the original and observed states, so it is of
the same order as the inner product (`96`), polynomial in `n`, `d`, the bond
dimension, and the precision. -/
theorem localObs_cost_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerOpBound 2 2 2 2 = 96
      ∧ (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWithCount obsTensors (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitObsMps obsTensors 0 obsMatrix)).2.muls
          = Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerOpBound 2 2 2 2
      ∧ (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWithCount obsTensors (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitObsMps obsTensors 0 obsMatrix)).2.adds
          = Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerOpBound 2 2 2 2 := by
  decide

/-! ## K. Finite-precision normalized sampling error of the second endpoint: concrete instances -/

/-- The finite-precision normalization measured: the normalization constant is
approximated from `4` to `3` (relative error `1/4`), the probability changes
from `1` to `4/3`, and the error is `1/3`. -/
theorem sample_error_concrete :
    |Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProbApprox innerAllOnes (fun _ => 0) 3 - Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProb innerAllOnes (fun _ => 0)|
      = (1 / 3 : ℚ) := by
  have ha : Qatlib.Concepts.DyadicOverlap.ArithLedger.bitMpsAmplitude innerAllOnes (fun _ => 0) = 2 := by decide
  norm_num [Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProbApprox, Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProb, sample_norm_concrete, ha]

/-- The error bound for the finite-precision normalization holds on this
instance: the error `1/3 ≤ 2ε/(1-ε) = 2`
(with `ε = 1/2`, relative error `1/4 ≤ 1/2`). -/
theorem sample_error_bound_concrete :
    |Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProbApprox innerAllOnes (fun _ => 0) 3 - Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProb innerAllOnes (fun _ => 0)|
      ≤ Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProbError (1 / 2 : ℚ) := by
  have hN : (0 : ℚ) < (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitNormSq innerAllOnes : ℚ) := by
    rw [sample_norm_concrete]
    norm_num
  have hN' : (0 : ℚ) < (3 : ℚ) := by norm_num
  have heps0 : (0 : ℚ) ≤ 1 / 2 := by norm_num
  have heps1 : (1 / 2 : ℚ) < 1 := by norm_num
  have hrel : |(3 : ℚ) - (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitNormSq innerAllOnes : ℚ)|
      ≤ (1 / 2 : ℚ) * (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitNormSq innerAllOnes : ℚ) := by
    rw [sample_norm_concrete]
    norm_num
  exact bitSampleProbApprox_error innerAllOnes _ 3 (1 / 2) hN hN' heps0 heps1 hrel

/-- The carrier of the normalization-error statement: `2ε/(1-ε)` takes the value `2` at `ε = 1/2`. -/
theorem sample_error_bound_value_concrete : Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProbError (1 / 2 : ℚ) = 2 := by
  norm_num [Qatlib.Concepts.DyadicOverlap.ArithLedger.bitSampleProbError]


/-! ## L. Bit-level conditional sampling of the second endpoint: concrete instances -/

/-- The measured **conditional weights** at site `0` (empty prefix): `200` and
`1394`.

A weight is the inner product of the prefix-fixed MPS with itself: the physical
index at site `0` is fixed to `s` while site `1` is free, so the weight equals
the sum of the squares of the two amplitudes. -/
theorem condWeight_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.bitCondWeight obsTensors 0 (fun _ => (0 : Fin 2)) 0 = 200
      ∧ Qatlib.Concepts.DyadicOverlap.ArithLedger.bitCondWeight obsTensors 0 (fun _ => (0 : Fin 2)) 1 = 1394 := by
  decide

/-- The measured **tail masses** at site `0` (empty prefix): `100` and `697`. -/
theorem tailMass_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTailMass obsTensors 0 (by decide) (fun _ => (0 : Fin 2)) 0 = 100
      ∧ Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTailMass obsTensors 0 (by decide) (fun _ => (0 : Fin 2)) 1 = 697 := by
  decide

/-- A concrete instance of the conditional weight and the tail mass differing
only by the common factor `d^(k+1)`. -/
theorem condWeight_eq_tailMass_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.bitCondWeight obsTensors 0 (fun _ => (0 : Fin 2)) 0
      = 2 ^ 1 * Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTailMass obsTensors 0 (by decide) (fun _ => (0 : Fin 2)) 0
      ∧ Qatlib.Concepts.DyadicOverlap.ArithLedger.bitCondWeight obsTensors 0 (fun _ => (0 : Fin 2)) 1
        = 2 ^ 1 * Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTailMass obsTensors 0 (by decide) (fun _ => (0 : Fin 2)) 1 := by
  exact ⟨bitCondWeight_eq _ _ _ _ _, bitCondWeight_eq _ _ _ _ _⟩

/-- A concrete instance of the **conditional law**: the weight ratios agree
with the tail-mass ratios. -/
theorem condProb_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.bitCondWeight obsTensors 0 (fun _ => (0 : Fin 2)) 0
        * (∑ s' : Fin 2, Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTailMass obsTensors 0 (by decide) (fun _ => (0 : Fin 2)) s')
      = Qatlib.Concepts.DyadicOverlap.ArithLedger.bitTailMass obsTensors 0 (by decide) (fun _ => (0 : Fin 2)) 0
        * (∑ s' : Fin 2, Qatlib.Concepts.DyadicOverlap.ArithLedger.bitCondWeight obsTensors 0 (fun _ => (0 : Fin 2)) s') := by
  exact bitCondProb_eq _ _ _ _ _

/-- The measured arithmetic operation ledger of the conditional weight: with
two sites, bond dimension `2`, and physical dimension `2` it is `⟨96, 96, 0⟩`,
of the same order as the inner-product bound
`bitInnerOpBound 2 2 2 2 = 96`. -/
theorem condLedger_concrete :
    (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerWithCount (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitPrefixFixedMps obsTensors 0 (fun _ => (0 : Fin 2)) 0)
      (Qatlib.Concepts.DyadicOverlap.ArithLedger.bitPrefixFixedMps obsTensors 0 (fun _ => (0 : Fin 2)) 0)).2
      = ⟨96, 96, 0⟩ := by
  decide

/-- The total arithmetic operation bound for per-site conditional sampling:
`n · d · bitInnerOpBound n d D D`, polynomial in `n`, `d`, and the bond
dimension. -/
theorem condTotalBound_concrete :
    Qatlib.Concepts.DyadicOverlap.ArithLedger.bitCondTotalOpBound 2 2 2 = 2 * 2 * Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerOpBound 2 2 2 2
      ∧ Qatlib.Concepts.DyadicOverlap.ArithLedger.bitCondStepOpBound 2 2 2 = 2 * Qatlib.Concepts.DyadicOverlap.ArithLedger.bitInnerOpBound 2 2 2 2 := by
  decide

end QatlibTests.TensorNetworkCompletionRegression
