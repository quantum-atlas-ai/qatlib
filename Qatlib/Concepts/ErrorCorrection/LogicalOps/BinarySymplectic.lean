/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.LinearAlgebra.Matrix.Rank
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Symplectic form and a measurement-update commutation lemma

This file records the phase-free Pauli-vector algebra used by stabilizer
measurements. A Pauli label is a pair of binary vectors `(x,z)`; the group
operation adds the vectors componentwise, so global signs are deliberately
omitted.  The symplectic form is the GF(2) commutator exponent.

The main update lemma converts generators that anticommute with the measured
Pauli by multiplying them with a fixed anticommuting generator.  The alternative
formula that branches on `omega gj ga` is also recorded, together with the
exact commutator formula; that literal branch does not preserve commutation
when `gj` commutes with the measured Pauli but anticommutes with `ga`.

The quotient and gate identities are phase-free statements about binary labels.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Qatlib.Concepts.ErrorCorrection.LogicalOps.BinarySymplectic

/-- A phase-free Pauli label: the `X` and `Z` binary supports. -/
abbrev PauliVec (n : Nat) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- Phase-free Pauli multiplication: add the two binary supports. -/
def mul {n : Nat} (P Q : PauliVec n) : PauliVec n :=
  (P.1 + Q.1, P.2 + Q.2)

/-- The phase-free identity Pauli. -/
def one {n : Nat} : PauliVec n := (0, 0)

/-- The GF(2)-valued symplectic commutator exponent. -/
def omega {n : Nat} (P Q : PauliVec n) : ZMod 2 :=
  ∑ i : Fin n, (P.1 i * Q.2 i + P.2 i * Q.1 i)

/-- Two is zero in the binary field. -/
lemma two_zmod : (2 : ZMod 2) = 0 := by
  change ((2 : Nat) : ZMod 2) = 0
  rw [ZMod.natCast_eq_zero_iff]

/-- Adding the binary unit to itself gives zero. -/
lemma one_add_one : (1 : ZMod 2) + 1 = 0 := by
  rw [← two_mul]
  rw [two_zmod, zero_mul]

/-- Every element of the binary field is zero or one. -/
lemma zmod_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h := ZMod.val_lt x
  have hv : x.val = 0 ∨ x.val = 1 := by omega
  rcases hv with h0 | h1
  · left
    exact (ZMod.val_eq_zero x).mp h0
  · right
    exact (ZMod.val_eq_one (by norm_num) x).mp h1

/-- The sum of the two orders of the same binary product vanishes. -/
lemma product_sum_zero (a b : ZMod 2) : a * b + b * a = 0 := by
  rw [mul_comm b a]
  rw [← two_mul]
  rw [two_zmod, zero_mul]

/-- Bilinearity in the left argument. -/
lemma omega_add_left {n : Nat} (A C B : PauliVec n) :
    omega (mul A C) B = omega A B + omega C B := by
  unfold omega mul
  simp only [Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Bilinearity in the right argument. -/
lemma omega_add_right {n : Nat} (A B C : PauliVec n) :
    omega A (mul B C) = omega A B + omega A C := by
  unfold omega mul
  simp only [Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The symplectic form is alternating over GF(2). -/
lemma omega_self {n : Nat} (A : PauliVec n) : omega A A = 0 := by
  unfold omega
  apply Finset.sum_eq_zero
  intro i _
  exact product_sum_zero (A.1 i) (A.2 i)

/-- The symplectic form is symmetric over GF(2). -/
lemma omega_symm {n : Nat} (A B : PauliVec n) : omega A B = omega B A := by
  unfold omega
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (A.1 i) (B.2 i), mul_comm (A.2 i) (B.1 i), add_comm]

/-- Evaluation against `(0, e_i)` exposes the `x_i` component. -/
lemma omega_single_right {n : Nat} (v : PauliVec n) (i : Fin n) :
    omega v ((0 : Fin n → ZMod 2), Pi.single i (1 : ZMod 2)) = v.1 i := by
  unfold omega
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    simp at hi

/-- Evaluation against `(e_i, 0)` exposes the `z_i` component. -/
lemma omega_single_left {n : Nat} (v : PauliVec n) (i : Fin n) :
    omega v (Pi.single i (1 : ZMod 2), (0 : Fin n → ZMod 2)) = v.2 i := by
  unfold omega
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    simp at hi

/-- The binary unit differs from zero. -/
lemma one_ne_zero_zmod2 : (1 : ZMod 2) ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_one, ZMod.val_zero] at this
  norm_num at this

/-- The symplectic form is nondegenerate over GF(2). -/
theorem omega_nondegenerate {n : Nat} (v : PauliVec n)
    (h : ∀ w : PauliVec n, omega v w = 0) : v = 0 := by
  by_contra hv
  have hx_or_hz : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra hh
    simp only [not_or, not_not] at hh
    exact hv (Prod.ext hh.1 hh.2)
  rcases hx_or_hz with hx | hz
  · have hne : ∃ i : Fin n, v.1 i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hx (funext fun i => h i)
    rcases hne with ⟨i, hi⟩
    have hi1 : v.1 i = 1 := by
      rcases zmod_eq_zero_or_one (v.1 i) with h0 | h1
      · exact False.elim (hi h0)
      · exact h1
    have hw := h ((0 : Fin n → ZMod 2), Pi.single i (1 : ZMod 2))
    rw [omega_single_right, hi1] at hw
    exact one_ne_zero_zmod2 hw
  · have hne : ∃ i : Fin n, v.2 i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hz (funext fun i => h i)
    rcases hne with ⟨i, hi⟩
    have hi1 : v.2 i = 1 := by
      rcases zmod_eq_zero_or_one (v.2 i) with h0 | h1
      · exact False.elim (hi h0)
      · exact h1
    have hw := h (Pi.single i (1 : ZMod 2), (0 : Fin n → ZMod 2))
    rw [omega_single_left, hi1] at hw
    exact one_ne_zero_zmod2 hw

/-- The zero label has zero left pairing with every label. -/
lemma omega_zero_left {n : Nat} (A : PauliVec n) : omega (0 : PauliVec n) A = 0 := by
  unfold omega
  simp

/-- Centralizer of a set of Pauli vectors. -/
def pauliCentralizer {n : Nat} (S : Set (PauliVec n)) : Set (PauliVec n) :=
  {v | ∀ s ∈ S, omega v s = 0}

/-- The centralizer as a `ZMod 2`-subspace. -/
def pauliCentralizerSubmodule {n : Nat} (S : Set (PauliVec n)) :
    Submodule (ZMod 2) (PauliVec n) where
  carrier := pauliCentralizer S
  zero_mem' := by
    intro s _
    exact omega_zero_left s
  add_mem' := by
    intro a b ha hb s hs
    rw [show a + b = mul a b by rfl]
    rw [omega_add_left, ha s hs, hb s hs, add_zero]
  smul_mem' := by
    intro a v hv s hs
    rcases zmod_eq_zero_or_one a with rfl | rfl
    · rw [zero_smul]
      exact omega_zero_left s
    · simpa using hv s hs

/-- The binary pairing is homogeneous in its first label. -/
lemma omega_smul_left {n : Nat} (a : ZMod 2) (A B : PauliVec n) :
    omega (a • A) B = a * omega A B := by
  rcases zmod_eq_zero_or_one a with rfl | rfl <;> simp [omega]

/-- The binary pairing is homogeneous in its second label. -/
lemma omega_smul_right {n : Nat} (A B : PauliVec n) (a : ZMod 2) :
    omega A (a • B) = a * omega A B := by
  rcases zmod_eq_zero_or_one a with rfl | rfl <;> simp [omega]

/-- The linear map `v ↦ (w ↦ omega v w)` into the dual. -/
def omegaMap (n : Nat) :
    PauliVec n →ₗ[ZMod 2] Module.Dual (ZMod 2) (PauliVec n) where
  toFun v :=
    { toFun := fun w => omega v w
      map_add' := by
        intro A B
        simpa [mul, Prod.add_def] using omega_add_right v A B
      map_smul' := by
        intro a A
        simpa using omega_smul_right v A a }
  map_add' := by
    intro A B
    apply LinearMap.ext
    intro w
    change omega (A + B) w = omega A w + omega B w
    rw [show A + B = mul A B by rfl, omega_add_left]
  map_smul' := by
    intro a A
    apply LinearMap.ext
    intro w
    change omega (a • A) w = a * omega A w
    rw [omega_smul_left]

/-- Nondegeneracy makes the map from binary labels to linear functionals injective. -/
lemma omegaMap_injective (n : Nat) : Function.Injective (omegaMap n) := by
  intro v w h
  have hzero : omegaMap n (v - w) = 0 := by
    rw [map_sub, h, sub_self]
  have hfun : ∀ z : PauliVec n, omega (v - w) z = 0 := by
    intro z
    have := congrFun (congrArg DFunLike.coe hzero) z
    simpa [omegaMap] using this
  exact sub_eq_zero.mp (omega_nondegenerate (v - w) hfun)

/-- The two binary supports have total dimension twice the number of qubits. -/
lemma finrank_pauliVec (n : Nat) :
    Module.finrank (ZMod 2) (PauliVec n) = 2 * n := by
  change Module.finrank (ZMod 2)
      ((Fin n → ZMod 2) × (Fin n → ZMod 2)) = 2 * n
  rw [Module.finrank_prod]
  simp
  omega

/-- Every linear functional on binary labels is represented by the symplectic pairing. -/
lemma omegaMap_surjective (n : Nat) : Function.Surjective (omegaMap n) := by
  have hdim : Module.finrank (ZMod 2) (PauliVec n) =
      Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (PauliVec n)) := by
    rw [Subspace.dual_finrank_eq]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
    (omegaMap_injective n)

/-- Hadamard on coordinate `i`: swap the `x_i` and `z_i` components. -/
def hadamardAt {n : Nat} (i : Fin n) (P : PauliVec n) : PauliVec n :=
  (fun j => if j = i then P.2 i else P.1 j,
   fun j => if j = i then P.1 i else P.2 j)

/-- Swapping the X and Z components at one site preserves the pairing. -/
lemma omega_hadamardAt {n : Nat} (i : Fin n) (P Q : PauliVec n) :
    omega (hadamardAt i P) (hadamardAt i Q) = omega P Q := by
  unfold omega hadamardAt
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst h
    simp [add_comm]
  · simp [h]

/-- Phase gate on coordinate `i`: `z_i ← z_i + x_i`. -/
def phaseAt {n : Nat} (i : Fin n) (P : PauliVec n) : PauliVec n :=
  (P.1, fun j => P.2 j + if j = i then P.1 i else 0)

/-- Every element of the binary field is its own additive inverse. -/
lemma add_self_zmod (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul]
  rw [two_zmod, zero_mul]

/-- The extra binary terms introduced by a phase update cancel. -/
lemma phase_term (a b c d : ZMod 2) :
    a * (b + c) + (d + a) * c = a * b + d * c := by
  ring_nf
  simp [two_zmod]

/-- Adding the X coordinate to the Z coordinate at one site preserves the pairing. -/
lemma omega_phaseAt {n : Nat} (i : Fin n) (P Q : PauliVec n) :
    omega (phaseAt i P) (phaseAt i Q) = omega P Q := by
  unfold omega phaseAt
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst h
    simpa using phase_term (P.1 j) (Q.2 j) (Q.1 j) (P.2 j)
  · simp [h]
/-- A pairwise-commuting set is contained in its centralizer. -/
lemma subset_pauliCentralizer_of_pairwise {n : Nat} {S : Set (PauliVec n)}
    (hS : ∀ a ∈ S, ∀ b ∈ S, omega a b = 0) :
    S ⊆ pauliCentralizer S := by
  intro a ha b hb
  exact hS a ha b hb

/-- The span of a pairwise-commuting set lies in the centralizer. -/
lemma span_le_pauliCentralizer_of_pairwise {n : Nat} {S : Set (PauliVec n)}
    (hS : ∀ a ∈ S, ∀ b ∈ S, omega a b = 0) :
    Submodule.span (ZMod 2) S ≤ pauliCentralizerSubmodule S := by
  apply Submodule.span_le.mpr
  intro a ha
  exact hS a ha

/-- The centralizer of a submodule, as a submodule. -/
def centralizerSubmodule {n : Nat} (S : Submodule (ZMod 2) (PauliVec n)) :
    Submodule (ZMod 2) (PauliVec n) :=
  pauliCentralizerSubmodule (S : Set (PauliVec n))

/-- Restriction of the symplectic pairing to a submodule. -/
def evalOnSpan {n : Nat} (S : Submodule (ZMod 2) (PauliVec n)) :
    PauliVec n →ₗ[ZMod 2] Module.Dual (ZMod 2) S :=
  (Submodule.dualRestrict S).comp (omegaMap n)

/-- The restricted pairing evaluates the given label against a vector in the span. -/
lemma evalOnSpan_apply {n : Nat} (S : Submodule (ZMod 2) (PauliVec n))
    (v : PauliVec n) (s : S) :
    evalOnSpan S v s = omega v s.1 := by
  simp [evalOnSpan, omegaMap, Submodule.dualRestrict_apply]

/-- Every linear functional on the span is realized by restricting a pairing. -/
lemma evalOnSpan_surjective {n : Nat} (S : Submodule (ZMod 2) (PauliVec n)) :
    Function.Surjective (evalOnSpan S) := by
  exact (Subspace.dualRestrict_surjective (W := S)).comp (omegaMap_surjective n)

/-- The kernel of the restriction map is the symplectic centralizer. -/
lemma evalOnSpan_ker {n : Nat} (S : Submodule (ZMod 2) (PauliVec n)) :
    LinearMap.ker (evalOnSpan S) = centralizerSubmodule S := by
  ext v
  constructor
  · intro hv s hs
    have hzero : evalOnSpan S v = 0 := (LinearMap.mem_ker).mp hv
    have hpoint := congrFun (congrArg DFunLike.coe hzero) ⟨s, hs⟩
    simpa [evalOnSpan_apply] using hpoint
  · intro hv
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro s
    simpa [evalOnSpan_apply] using hv s.1 s.2

/-- The centralizer dimension theorem for a submodule of Pauli vectors. -/
theorem centralizer_finrank {n : Nat} (S : Submodule (ZMod 2) (PauliVec n)) :
    Module.finrank (ZMod 2) (centralizerSubmodule S) =
      2 * n - Module.finrank (ZMod 2) S := by
  have hrange : LinearMap.range (evalOnSpan S) = ⊤ :=
    LinearMap.range_eq_top.mpr (evalOnSpan_surjective S)
  have hrank : Module.finrank (ZMod 2) (LinearMap.range (evalOnSpan S)) =
      Module.finrank (ZMod 2) S := by
    rw [hrange, finrank_top]
    simp
  have hrn := LinearMap.finrank_range_add_finrank_ker (evalOnSpan S)
  rw [hrank, evalOnSpan_ker] at hrn
  rw [finrank_pauliVec] at hrn
  omega

/-- CNOT with control `i` and target `j` on the Pauli frame. -/
def cnotAt {n : Nat} (i j : Fin n) (_h : i ≠ j) (P : PauliVec n) : PauliVec n :=
  (fun k => if k = j then P.1 j + P.1 i else P.1 k,
   fun k => if k = i then P.2 i + P.2 j else P.2 k)

/-- The changed binary terms in the controlled-NOT pairing cancel. -/
lemma cnot_term (a b c d e f g h : ZMod 2) :
    (a * (f + h) + (b + d) * e) +
      ((c + a) * h + d * (g + e)) =
      (a * f + b * e) + (c * h + d * g) := by
  ring_nf
  simp [two_zmod]

/-- Controlled-NOT on distinct sites preserves the binary symplectic pairing. -/
lemma omega_cnotAt {n : Nat} (i j : Fin n) (h : i ≠ j) (P Q : PauliVec n) :
    omega (cnotAt i j h P) (cnotAt i j h Q) = omega P Q := by
  dsimp only [omega, cnotAt]
  conv_lhs =>
    rw [Finset.sum_eq_sum_sdiff_singleton_add
      (s := (Finset.univ : Finset (Fin n))) (i := i) (by simp)]
    rw [Finset.sum_eq_sum_sdiff_singleton_add
      (s := (Finset.univ : Finset (Fin n)) \ {i}) (i := j) (by simp [h.symm])]
  conv_rhs =>
    rw [Finset.sum_eq_sum_sdiff_singleton_add
      (s := (Finset.univ : Finset (Fin n))) (i := i) (by simp)]
    rw [Finset.sum_eq_sum_sdiff_singleton_add
      (s := (Finset.univ : Finset (Fin n)) \ {i}) (i := j) (by simp [h.symm])]
  have hrest :
      (∑ x ∈ (Finset.univ \ {i}) \ {j},
        (((if x = j then P.1 j + P.1 i else P.1 x) *
            if x = i then Q.2 i + Q.2 j else Q.2 x) +
          (if x = i then P.2 i + P.2 j else P.2 x) *
            if x = j then Q.1 j + Q.1 i else Q.1 x)) =
      (∑ x ∈ (Finset.univ \ {i}) \ {j},
        (P.1 x * Q.2 x + P.2 x * Q.1 x)) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨hxi, hxj⟩
    simp [hxi, hxj]
  rw [hrest]
  simp [h, h.symm]
  ring_nf
  simp [two_zmod]

/-- Applying the binary controlled-NOT coordinate map twice gives the original label. -/
lemma cnotAt_involutive {n : Nat} (i j : Fin n) (h : i ≠ j) (P : PauliVec n) :
    cnotAt i j h (cnotAt i j h P) = P := by
  apply Prod.ext <;> funext k
  · by_cases hkj : k = j
    · subst k
      simp [cnotAt, h, add_assoc, add_self_zmod]
    · simp [cnotAt, hkj]
  · by_cases hki : k = i
    · subst k
      simp [cnotAt, h, h.symm, add_assoc, add_self_zmod]
    · simp [cnotAt, hki]
/-- Update generators that anticommute with the measured `P` by multiplying
them with the fixed anticommuting generator `ga`.  Generators commuting with
`P` are left unchanged. -/
def measurementUpdate {n : Nat} (P ga gj : PauliVec n) : PauliVec n :=
  if omega P gj = 1 then mul gj ga else gj

/-- Every updated generator commutes with the measured Pauli. -/
lemma measurementUpdate_commutes {n : Nat} (P ga gj : PauliVec n)
    (hPga : omega P ga = 1) :
    omega P (measurementUpdate P ga gj) = 0 := by
  unfold measurementUpdate
  by_cases h : omega P gj = 1
  · simp [h]
    rw [omega_add_right, h, hPga, one_add_one]
  · rcases zmod_eq_zero_or_one (omega P gj) with h0 | h1
    · simp [h0]
    · exact False.elim (h h1)

/-- The literal branch written in terms of `omega gj ga`, kept to record its
precise commutator behavior.  It does not generally preserve commutation with
the measured `P`. -/
def generatorPairUpdate {n : Nat} (_P ga gj : PauliVec n) : PauliVec n :=
  if omega gj ga = 1 then mul gj ga else gj

/-- Exact commutator exponent of `generatorPairUpdate`; if `omega P gj = 0`, the
branch with `omega gj ga = 1` contributes an extra `1`. -/
lemma generatorPairUpdate_commutator {n : Nat} (P ga gj : PauliVec n)
    (hPga : omega P ga = 1) :
    omega P (generatorPairUpdate P ga gj) =
      if omega gj ga = 1 then omega P gj + 1 else omega P gj := by
  unfold generatorPairUpdate
  by_cases h : omega gj ga = 1
  · simp [h, omega_add_right, hPga]
  · simp [h]

/-- The literal branch is not a commutation-preserving update when `gj`
commutes with the measured `P` but anticommutes with `ga`. -/
lemma generatorPairUpdate_anticommutes_of_commuting {n : Nat} (P ga gj : PauliVec n)
    (hPga : omega P ga = 1) (hPgj : omega P gj = 0)
    (hgjga : omega gj ga = 1) :
    omega P (generatorPairUpdate P ga gj) = 1 := by
  rw [generatorPairUpdate_commutator P ga gj hPga]
  simp [hgjga, hPgj]

/-- The logical Pauli quotient `centralizer(S) / S`, with `S` viewed as a
subspace of its centralizer. -/
abbrev LogicalPauli {n : Nat} (S : Submodule (ZMod 2) (PauliVec n)) :=
  centralizerSubmodule S ⧸ Submodule.comap (centralizerSubmodule S).subtype S

/-- Counting only: a pairwise-commuting stabilizer subspace `S` with
`finrank S = m` has a `2(n-m)`-dimensional logical Pauli quotient.  This is not
a distance, decoder, state or measurement-semantics statement. -/
theorem logicalPauli_finrank {n : Nat} (S : Submodule (ZMod 2) (PauliVec n))
    (hS : S ≤ centralizerSubmodule S) :
    Module.finrank (ZMod 2) (LogicalPauli S) =
      2 * (n - Module.finrank (ZMod 2) S) := by
  let N : Submodule (ZMod 2) (centralizerSubmodule S) :=
    Submodule.comap (centralizerSubmodule S).subtype S
  have hN : Module.finrank (ZMod 2) N = Module.finrank (ZMod 2) S := by
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hS)
  have hq : Module.finrank (ZMod 2) (centralizerSubmodule S ⧸ N) =
      Module.finrank (ZMod 2) (centralizerSubmodule S) -
        Module.finrank (ZMod 2) N :=
    Submodule.finrank_quotient (R := ZMod 2) N
  have hmono : Module.finrank (ZMod 2) S ≤
      Module.finrank (ZMod 2) (centralizerSubmodule S) :=
    Submodule.finrank_mono hS
  rw [centralizer_finrank] at hmono
  have hm : Module.finrank (ZMod 2) S ≤ n := by omega
  change Module.finrank (ZMod 2) (centralizerSubmodule S ⧸ N) =
    2 * (n - Module.finrank (ZMod 2) S)
  rw [hq, hN, centralizer_finrank]
  omega

/-- The stabilizer-code count `k = n - m` (with `m = finrank S`). -/
noncomputable def logicalQubits {n : Nat} (S : Submodule (ZMod 2) (PauliVec n)) : Nat :=
  n - Module.finrank (ZMod 2) S

/-- The same count written as `2 * k`, where `k = n - m`; this is only a
dimension count, not a construction of logical operators or a distance claim. -/
theorem logicalPauli_finrank_eq_two_mul_logicalQubits {n : Nat}
    (S : Submodule (ZMod 2) (PauliVec n)) (hS : S ≤ centralizerSubmodule S) :
    Module.finrank (ZMod 2) (LogicalPauli S) = 2 * logicalQubits S := by
  simpa [logicalQubits] using logicalPauli_finrank (n := n) S hS

/-- The quotient submodule `S` viewed inside `centralizerSubmodule S`. -/
abbrev logicalSubmodule {n : Nat} (S : Submodule (ZMod 2) (PauliVec n)) :
    Submodule (ZMod 2) (centralizerSubmodule S) :=
  Submodule.comap (centralizerSubmodule S).subtype S

/-- The left representative functional for the induced form, well-defined on
the quotient because centralizer elements annihilate `S`. -/
noncomputable def logicalOmegaLeft {n : Nat} (S : Submodule (ZMod 2) (PauliVec n))
    (x : centralizerSubmodule S) : LogicalPauli S -> ZMod 2 :=
  Quotient.lift (fun y : centralizerSubmodule S => omega x.1 y.1) (by
    intro y y' hyy
    have hmem : y - y' ∈ logicalSubmodule S :=
      (Submodule.quotientRel_def (logicalSubmodule S)).mp hyy
    have hmemS : (y - y').1 ∈ S := by
      simpa [logicalSubmodule] using hmem
    have hx0 : omega x.1 (y.1 - y'.1) = 0 :=
      x.2 (y.1 - y'.1) hmemS
    have hy : y.1 = y'.1 + (y.1 - y'.1) :=
      (add_sub_cancel y'.1 y.1).symm
    calc
      omega x.1 y.1 = omega x.1 (y'.1 + (y.1 - y'.1)) := by
        exact congrArg (fun t => omega x.1 t) hy
      _ = omega x.1 y'.1 + omega x.1 (y.1 - y'.1) := by
        rw [show y'.1 + (y.1 - y'.1) = mul y'.1 (y.1 - y'.1) by rfl,
          omega_add_right]
      _ = omega x.1 y'.1 := by rw [hx0, add_zero])

/-- The induced symplectic form on `LogicalPauli S`, constructed by lifting
`omega` through the quotient. -/
noncomputable def logicalOmega {n : Nat} (S : Submodule (ZMod 2) (PauliVec n)) :
    LogicalPauli S -> LogicalPauli S -> ZMod 2 :=
  Quotient.lift (fun x : centralizerSubmodule S => logicalOmegaLeft S x) (by
    intro x x' hxx
    have hmem : x - x' ∈ logicalSubmodule S :=
      (Submodule.quotientRel_def (logicalSubmodule S)).mp hxx
    have hmemS : (x - x').1 ∈ S := by
      simpa [logicalSubmodule] using hmem
    funext q
    refine Quotient.inductionOn q ?_
    intro y
    have hxeq : x.1 = x'.1 + (x.1 - x'.1) :=
      (add_sub_cancel x'.1 x.1).symm
    have hzero : omega (x.1 - x'.1) y.1 = 0 := by
      rw [omega_symm]
      exact y.2 (x.1 - x'.1) hmemS
    calc
      omega x.1 y.1 = omega (x'.1 + (x.1 - x'.1)) y.1 := by
        exact congrArg (fun t => omega t y.1) hxeq
      _ = omega x'.1 y.1 + omega (x.1 - x'.1) y.1 := by
        rw [show x'.1 + (x.1 - x'.1) = mul x'.1 (x.1 - x'.1) by rfl,
          omega_add_left]
      _ = omega x'.1 y.1 := by rw [hzero, add_zero])

/-- The induced form on the logical quotient is alternating. -/
lemma logicalOmega_self {n : Nat} (S : Submodule (ZMod 2) (PauliVec n))
    (x : LogicalPauli S) : logicalOmega S x x = 0 := by
  refine Quotient.inductionOn x ?_
  intro x
  simp [logicalOmega, logicalOmegaLeft, omega_self]

/-- The induced binary form on the logical quotient is symmetric. -/
lemma logicalOmega_symm {n : Nat} (S : Submodule (ZMod 2) (PauliVec n))
    (x y : LogicalPauli S) :
    logicalOmega S x y = logicalOmega S y x := by
  refine Quotient.inductionOn x ?_
  intro x
  refine Quotient.inductionOn y ?_
  intro y
  simp [logicalOmega, logicalOmegaLeft, omega_symm]

/-- On quotient representatives the logical pairing is the original alternating form. -/
lemma logicalOmega_mk_mk {n : Nat} (S : Submodule (ZMod 2) (PauliVec n))
    (x y : centralizerSubmodule S) :
    logicalOmega S (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      omega x.1 y.1 := by
  simp [logicalOmega, logicalOmegaLeft, Submodule.Quotient.mk, Quotient.lift_mk]

/-- The induced form is nondegenerate on `centralizer(S)/S` when `S` is an
isotropic stabilizer subspace. -/
theorem logicalOmega_nondegenerate {n : Nat} (S : Submodule (ZMod 2) (PauliVec n))
    (hS : S ≤ centralizerSubmodule S) :
    ∀ x : LogicalPauli S, (∀ y : LogicalPauli S, logicalOmega S x y = 0) -> x = 0 := by
  intro x hx
  revert hx
  refine Quotient.inductionOn x ?_
  intro x0 hx
  have hx0CC : x0.1 ∈ centralizerSubmodule (centralizerSubmodule S) := by
    intro y hy
    let yc : centralizerSubmodule S := ⟨y, hy⟩
    have h := hx (Submodule.Quotient.mk yc)
    change logicalOmega S (Submodule.Quotient.mk x0) (Submodule.Quotient.mk yc) = 0 at h
    simpa only [logicalOmega_mk_mk, yc] using h
  have hSCC : S ≤ centralizerSubmodule (centralizerSubmodule S) := by
    intro s hs y hy
    rw [omega_symm]
    exact hy s hs
  have hm : Module.finrank (ZMod 2) S ≤ n := by
    have hmono : Module.finrank (ZMod 2) S ≤
        Module.finrank (ZMod 2) (centralizerSubmodule S) :=
      Submodule.finrank_mono hS
    rw [centralizer_finrank] at hmono
    omega
  have hdim : Module.finrank (ZMod 2) S =
      Module.finrank (ZMod 2) (centralizerSubmodule (centralizerSubmodule S)) := by
    rw [centralizer_finrank (centralizerSubmodule S), centralizer_finrank S]
    omega
  have hEq : S = centralizerSubmodule (centralizerSubmodule S) :=
    Submodule.eq_of_le_of_finrank_eq hSCC hdim
  have hx0S : x0.1 ∈ S := by
    rw [← hEq] at hx0CC
    exact hx0CC
  exact (Submodule.Quotient.mk_eq_zero (logicalSubmodule S)).mpr
    (by simpa [logicalSubmodule] using hx0S)

/-- The induced quotient form is alternating, symmetric and nondegenerate,
and the quotient has the expected `2(n-m)` dimension. -/
theorem logicalPauli_symplectic_structure {n : Nat}
    (S : Submodule (ZMod 2) (PauliVec n)) (hS : S ≤ centralizerSubmodule S) :
    (∀ x : LogicalPauli S, logicalOmega S x x = 0) ∧
      (∀ x y : LogicalPauli S, logicalOmega S x y = logicalOmega S y x) ∧
      (∀ x : LogicalPauli S, (∀ y : LogicalPauli S, logicalOmega S x y = 0) -> x = 0) ∧
      Module.finrank (ZMod 2) (LogicalPauli S) = 2 * (n - Module.finrank (ZMod 2) S) := by
  refine ⟨logicalOmega_self S, ?_, ?_, logicalPauli_finrank S hS⟩
  · intro x y
    exact logicalOmega_symm S x y
  · intro x
    exact logicalOmega_nondegenerate S hS x

namespace Repetition3

/-- `Z` support of the first repetition-code generator `Z1 Z2`. -/
def z1 : Fin 3 -> ZMod 2 := ![1, 1, 0]

/-- `Z` support of the second repetition-code generator `Z2 Z3`. -/
def z2 : Fin 3 -> ZMod 2 := ![0, 1, 1]

/-- The phase-free generator `Z1 Z2` (all `X` components vanish). -/
def g1 : PauliVec 3 := (0, z1)

/-- The phase-free generator `Z2 Z3` (all `X` components vanish). -/
def g2 : PauliVec 3 := (0, z2)

/-- The stabilizer subspace spanned by the two repetition-code generators. -/
def S : Submodule (ZMod 2) (PauliVec 3) :=
  Submodule.span (ZMod 2) ({g1, g2} : Set (PauliVec 3))

/-- The first repetition-code generator is nonzero. -/
lemma g1_ne_zero : g1 ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : PauliVec 3 => p.2 0) h
  norm_num [g1, z1] at h0

/-- The second repetition-code generator is nonzero. -/
lemma g2_ne_zero : g2 ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : PauliVec 3 => p.2 1) h
  norm_num [g2, z2] at h1

/-- The two repetition-code generators are distinct. -/
lemma g1_ne_g2 : g1 ≠ g2 := by
  intro h
  have h2 := congrArg (fun p : PauliVec 3 => p.2 2) h
  simp [g1, g2, z1, z2] at h2

/-- The first repetition-code generator commutes with the second. -/
lemma omega_g1_g2 : omega g1 g2 = 0 := by
  simp [omega, g1, g2, z1, z2]

/-- The second repetition-code generator commutes with the first. -/
lemma omega_g2_g1 : omega g2 g1 = 0 := by
  rw [omega_symm]
  exact omega_g1_g2

/-- The two repetition-code generators are linearly independent. -/
lemma linearIndependent_g1_g2 : LinearIndependent (ZMod 2) ![g1, g2] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h2 := congrArg (fun p : PauliVec 3 => p.2 2) h
  have ht : t = 0 := by
    simpa [g1, g2, z1, z2] using h2
  have h0 := congrArg (fun p : PauliVec 3 => p.2 0) h
  have hs : s = 0 := by
    simpa [g1, g2, z1, z2, ht] using h0
  exact ⟨hs, ht⟩

/-- The range of the two-coordinate family is the pair of repetition-code generators. -/
lemma range_g1_g2 : Set.range ![g1, g2] = ({g1, g2} : Set (PauliVec 3)) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- The repetition-code generator span has dimension two. -/
lemma finrank_S : Module.finrank (ZMod 2) S = 2 := by
  have hspan : S = Submodule.span (ZMod 2) (Set.range ![g1, g2]) := by
    unfold S
    rw [range_g1_g2]
  rw [hspan, finrank_span_eq_card linearIndependent_g1_g2]
  simp

/-- Any pair of repetition-code generators has zero symplectic pairing. -/
lemma pairwise_generators :
    ∀ a ∈ ({g1, g2} : Set (PauliVec 3)),
      ∀ b ∈ ({g1, g2} : Set (PauliVec 3)), omega a b = 0 := by
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact omega_self g1
  · exact omega_g1_g2
  · exact omega_g2_g1
  · exact omega_self g2

/-- Commutation with both repetition generators suffices for membership in their span centralizer. -/
lemma mem_centralizer_of_generators (a : PauliVec 3)
    (h1 : omega a g1 = 0) (h2 : omega a g2 = 0) :
    a ∈ centralizerSubmodule S := by
  intro s hs
  dsimp [S] at hs
  refine Submodule.span_induction (p := fun x _ => omega a x = 0) ?_ ?_ ?_ ?_ hs
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  · simp [omega]
  · intro x y hx hy hx0 hy0
    rw [show x + y = mul x y by rfl, omega_add_right, hx0, hy0, add_zero]
  · intro b x hx hx0
    rw [omega_smul_right, hx0, mul_zero]

/-- The first repetition generator lies in the centralizer of the generator span. -/
lemma g1_mem_centralizer : g1 ∈ centralizerSubmodule S :=
  mem_centralizer_of_generators g1 (omega_self g1) omega_g1_g2

/-- The second repetition generator lies in the centralizer of the generator span. -/
lemma g2_mem_centralizer : g2 ∈ centralizerSubmodule S :=
  mem_centralizer_of_generators g2 omega_g2_g1 (omega_self g2)

/-- The repetition-code generator span is contained in its centralizer. -/
lemma S_le_centralizer : S ≤ centralizerSubmodule S := by
  unfold S
  apply Submodule.span_le.mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · simpa [S] using g1_mem_centralizer
  · simpa [S] using g2_mem_centralizer

/-- The repetition-code centralizer has binary dimension four. -/
theorem centralizer_finrank_eq_four :
    Module.finrank (ZMod 2) (centralizerSubmodule S) = 4 := by
  rw [centralizer_finrank, finrank_S]

/-- The repetition-code logical quotient has binary dimension two. -/
theorem logicalPauli_finrank_eq_two :
    Module.finrank (ZMod 2) (LogicalPauli S) = 2 := by
  rw [logicalPauli_finrank S S_le_centralizer, finrank_S]

/-- The three-qubit repetition code has one logical qubit. -/
theorem logical_qubits_eq_one : logicalQubits S = 1 := by
  unfold logicalQubits
  rw [finrank_S]

/-- The concrete repetition-code algebra: two independent commuting
generators, centralizer dimension four, and one logical qubit. -/
theorem repetition3_stabilizer_summary :
    g1 ≠ 0 ∧ g2 ≠ 0 ∧ g1 ≠ g2 ∧
      omega g1 g2 = 0 ∧
      Module.finrank (ZMod 2) S = 2 ∧
      Module.finrank (ZMod 2) (centralizerSubmodule S) = 4 ∧
      Module.finrank (ZMod 2) (LogicalPauli S) = 2 ∧
      logicalQubits S = 1 := by
  exact ⟨g1_ne_zero, g2_ne_zero, g1_ne_g2, omega_g1_g2, finrank_S,
    centralizer_finrank_eq_four, logicalPauli_finrank_eq_two, logical_qubits_eq_one⟩

end Repetition3

namespace Shor9

/-- Zero vector on nine bits. -/
def z0 : Fin 9 → ZMod 2 := ![0,0,0,0,0,0,0,0,0]

/-- Z support of the first three-qubit block, first check. -/
def z1 : Fin 9 → ZMod 2 := ![1,1,0,0,0,0,0,0,0]

/-- Z support of the first three-qubit block, second check. -/
def z2 : Fin 9 → ZMod 2 := ![0,1,1,0,0,0,0,0,0]

/-- Z support of the second block, first check. -/
def z3 : Fin 9 → ZMod 2 := ![0,0,0,1,1,0,0,0,0]

/-- Z support of the second block, second check. -/
def z4 : Fin 9 → ZMod 2 := ![0,0,0,0,1,1,0,0,0]

/-- Z support of the third block, first check. -/
def z5 : Fin 9 → ZMod 2 := ![0,0,0,0,0,0,1,1,0]

/-- Z support of the third block, second check. -/
def z6 : Fin 9 → ZMod 2 := ![0,0,0,0,0,0,0,1,1]

/-- X support of the first six-qubit check. -/
def x7 : Fin 9 → ZMod 2 := ![1,1,1,1,1,1,0,0,0]

/-- X support of the second six-qubit check. -/
def x8 : Fin 9 → ZMod 2 := ![0,0,0,1,1,1,1,1,1]

/-- The six block Z checks. -/
def g1 : PauliVec 9 := (z0, z1)
/-- A binary label for a two-site Z stabilizer generator of the Shor code. -/
def g2 : PauliVec 9 := (z0, z2)
/-- A binary label for a two-site Z stabilizer generator of the Shor code. -/
def g3 : PauliVec 9 := (z0, z3)
/-- A binary label for a two-site Z stabilizer generator of the Shor code. -/
def g4 : PauliVec 9 := (z0, z4)
/-- A binary label for a two-site Z stabilizer generator of the Shor code. -/
def g5 : PauliVec 9 := (z0, z5)
/-- A binary label for a two-site Z stabilizer generator of the Shor code. -/
def g6 : PauliVec 9 := (z0, z6)

/-- The two six-qubit X checks. -/
def g7 : PauliVec 9 := (x7, z0)
/-- The X stabilizer supported on the last two blocks of three qubits. -/
def g8 : PauliVec 9 := (x8, z0)

/-- The eight Shor-code generators, indexed by `Fin 8`. -/
def gens : Fin 8 → PauliVec 9 := ![g1, g2, g3, g4, g5, g6, g7, g8]

/-- The GF(2) stabilizer subspace generated by the eight checks. -/
def S : Submodule (ZMod 2) (PauliVec 9) :=
  Submodule.span (ZMod 2) (Set.range gens)

/-- Every pair of the eight Shor-code generators has zero symplectic pairing. -/
lemma omega_gens (i j : Fin 8) : omega (gens i) (gens j) = 0 := by
  fin_cases i <;> fin_cases j <;> decide

/-- The X coordinate at site 0 of a Shor generator combination is computed by the corresponding generator coefficients. -/
lemma combo_x0 (c : Fin 8 → ZMod 2) :
    (∑ i, c i • gens i).1 0 = c 6 := by
  simp [gens, g1, g2, g3, g4, g5, g6, g7, g8, z0, z1, z2, z3, z4, z5, z6, x7, x8,
    Fin.sum_univ_eight]
/-- The X coordinate at site 6 of a Shor generator combination is computed by the corresponding generator coefficients. -/
lemma combo_x6 (c : Fin 8 → ZMod 2) :
    (∑ i, c i • gens i).1 6 = c 7 := by
  simp [gens, g1, g2, g3, g4, g5, g6, g7, g8, z0, z1, z2, z3, z4, z5, z6, x7, x8,
    Fin.sum_univ_eight]

/-- The Z coordinate at site 0 of a Shor generator combination is computed by the corresponding generator coefficients. -/
lemma combo_z0 (c : Fin 8 → ZMod 2) :
    (∑ i, c i • gens i).2 0 = c 0 := by
  simp [gens, g1, g2, g3, g4, g5, g6, g7, g8, z0, z1, z2, z3, z4, z5, z6, x7, x8,
    Fin.sum_univ_eight]

/-- The Z coordinate at site 2 of a Shor generator combination is computed by the corresponding generator coefficients. -/
lemma combo_z2 (c : Fin 8 → ZMod 2) :
    (∑ i, c i • gens i).2 2 = c 1 := by
  simp [gens, g1, g2, g3, g4, g5, g6, g7, g8, z0, z1, z2, z3, z4, z5, z6, x7, x8,
    Fin.sum_univ_eight]

/-- The Z coordinate at site 3 of a Shor generator combination is computed by the corresponding generator coefficients. -/
lemma combo_z3 (c : Fin 8 → ZMod 2) :
    (∑ i, c i • gens i).2 3 = c 2 := by
  simp [gens, g1, g2, g3, g4, g5, g6, g7, g8, z0, z1, z2, z3, z4, z5, z6, x7, x8,
    Fin.sum_univ_eight]

/-- The Z coordinate at site 5 of a Shor generator combination is computed by the corresponding generator coefficients. -/
lemma combo_z5 (c : Fin 8 → ZMod 2) :
    (∑ i, c i • gens i).2 5 = c 3 := by
  simp [gens, g1, g2, g3, g4, g5, g6, g7, g8, z0, z1, z2, z3, z4, z5, z6, x7, x8,
    Fin.sum_univ_eight]

/-- The Z coordinate at site 6 of a Shor generator combination is computed by the corresponding generator coefficients. -/
lemma combo_z6 (c : Fin 8 → ZMod 2) :
    (∑ i, c i • gens i).2 6 = c 4 := by
  simp [gens, g1, g2, g3, g4, g5, g6, g7, g8, z0, z1, z2, z3, z4, z5, z6, x7, x8,
    Fin.sum_univ_eight]

/-- The Z coordinate at site 8 of a Shor generator combination is computed by the corresponding generator coefficients. -/
lemma combo_z8 (c : Fin 8 → ZMod 2) :
    (∑ i, c i • gens i).2 8 = c 5 := by
  simp [gens, g1, g2, g3, g4, g5, g6, g7, g8, z0, z1, z2, z3, z4, z5, z6, x7, x8,
    Fin.sum_univ_eight]

/-- The eight Shor-code generators are linearly independent. -/
lemma linearIndependent_gens : LinearIndependent (ZMod 2) gens := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  have hx0 : c 6 = 0 := by
    have h0 := congrArg (fun p : PauliVec 9 => p.1 0) h
    simpa [combo_x0] using h0
  have hx6 : c 7 = 0 := by
    have h6 := congrArg (fun p : PauliVec 9 => p.1 6) h
    simpa [combo_x6] using h6
  have hz0 : c 0 = 0 := by
    have h0 := congrArg (fun p : PauliVec 9 => p.2 0) h
    simpa [combo_z0] using h0
  have hz2 : c 1 = 0 := by
    have h2 := congrArg (fun p : PauliVec 9 => p.2 2) h
    simpa [combo_z2] using h2
  have hz3 : c 2 = 0 := by
    have h3 := congrArg (fun p : PauliVec 9 => p.2 3) h
    simpa [combo_z3] using h3
  have hz5 : c 3 = 0 := by
    have h5 := congrArg (fun p : PauliVec 9 => p.2 5) h
    simpa [combo_z5] using h5
  have hz6 : c 4 = 0 := by
    have h6 := congrArg (fun p : PauliVec 9 => p.2 6) h
    simpa [combo_z6] using h6
  have hz8 : c 5 = 0 := by
    have h8 := congrArg (fun p : PauliVec 9 => p.2 8) h
    simpa [combo_z8] using h8
  intro i
  fin_cases i <;> assumption

/-- The Shor-code generator span has dimension eight. -/
lemma finrank_S : Module.finrank (ZMod 2) S = 8 := by
  unfold S
  rw [finrank_span_eq_card linearIndependent_gens]
  simp

/-- Each Shor-code generator commutes with its entire generator span. -/
lemma gens_mem_centralizer (i : Fin 8) : gens i ∈ centralizerSubmodule S := by
  intro s hs
  dsimp [S] at hs
  refine Submodule.span_induction (p := fun x _ => omega (gens i) x = 0) ?_ ?_ ?_ ?_ hs
  · intro x hx
    rcases hx with ⟨j, rfl⟩
    exact omega_gens i j
  · simp [omega]
  · intro x y hx hy hx0 hy0
    rw [show x + y = mul x y by rfl, omega_add_right, hx0, hy0, add_zero]
  · intro b x hx hx0
    rw [omega_smul_right, hx0, mul_zero]

/-- The Shor-code generator span is contained in its centralizer. -/
lemma S_le_centralizer : S ≤ centralizerSubmodule S := by
  unfold S
  apply Submodule.span_le.mpr
  intro x hx
  rcases hx with ⟨i, rfl⟩
  exact gens_mem_centralizer i

/-- The Shor-code centralizer has binary dimension ten. -/
theorem centralizer_finrank_eq_ten :
    Module.finrank (ZMod 2) (centralizerSubmodule S) = 10 := by
  rw [centralizer_finrank, finrank_S]

/-- The Shor-code logical quotient has binary dimension two. -/
theorem logicalPauli_finrank_eq_two :
    Module.finrank (ZMod 2) (LogicalPauli S) = 2 := by
  rw [logicalPauli_finrank S S_le_centralizer, finrank_S]

/-- The nine-qubit Shor code has one logical qubit. -/
theorem shor9_logical_qubits_eq_one : logicalQubits S = 1 := by
  unfold logicalQubits
  rw [finrank_S]

/-- Finite Shor-code stabilizer algebra: eight independent pairwise-commuting
generators, centralizer dimension ten, and one logical qubit by the general
dimension count.  No distance, decoder, fault-tolerance or threshold claim. -/
theorem shor9_stabilizer_summary :
    (∀ i j : Fin 8, omega (gens i) (gens j) = 0) ∧
      Module.finrank (ZMod 2) S = 8 ∧
      Module.finrank (ZMod 2) (centralizerSubmodule S) = 10 ∧
      Module.finrank (ZMod 2) (LogicalPauli S) = 2 ∧
      logicalQubits S = 1 := by
  exact ⟨omega_gens, finrank_S, centralizer_finrank_eq_ten,
    logicalPauli_finrank_eq_two, shor9_logical_qubits_eq_one⟩

end Shor9

end Qatlib.Concepts.ErrorCorrection.LogicalOps.BinarySymplectic
