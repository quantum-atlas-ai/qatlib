/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SignalJing26.MultivarQSP.Sources.TrigPolynomial
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Ring

/-!
# Fourier support of multivariate query words

For [JingWangYuZhang2026], Propositions 4 and 7, expand a
[multivariate signal-processing word](https://arxiv.org/abs/2610.03393v1)
of fixed matrices and diagonal phase queries into the group algebra
of integer frequency vectors. Dedekind independence then identifies the expansion
with any trigonometric polynomial that the word implements pointwise.

The `Rz` case uses half angles. The forward and inverse cases use full angles
and model the scalar-unitary restriction of the controlled oracles in Equation (7).
The degree argument also applies to fixed matrices without a unitarity assumption.
-/

@[expose] public section

namespace Qatlib.Papers.SignalJing26

open Qatlib.Papers.SignalJing26.MultivarQSP.Sources
open scoped BigOperators

set_option autoImplicit false

variable {N : ℕ} {ι : Type*}

/-- The three phase query kinds, each with two control sectors. -/
inductive QueryKind where
  | rz | forward | inverse
  deriving DecidableEq

/-- The exponent contributed by a query on the given control bit. -/
def QueryKind.exponent : QueryKind → Bool → ℤ
  | .rz, false => -1
  | .rz, true => 1
  | .forward, false => 0
  | .forward, true => 1
  | .inverse, false => -1
  | .inverse, true => 0

/-- A fixed gate or one query on coordinate `j`. The bit of a basis state identifies
the query's control sector, allowing other registers to be present in the basis. -/
inductive PhaseGate (N : ℕ) (ι : Type*) where
  | fixed (matrix : Matrix ι ι ℂ)
  | query (j : Fin N) (kind : QueryKind) (bit : ι → Bool)

/-- Count queries of a specified kind to one coordinate in the word. -/
def queryCount : List (PhaseGate N ι) → Fin N → QueryKind → ℕ
  | [], _, _ => 0
  | .fixed _ :: word, j, kind => queryCount word j kind
  | .query k mode _ :: word, j, kind =>
      (if k = j ∧ mode = kind then 1 else 0) + queryCount word j kind

/-- The actual matrix of one gate at the supplied phases. For an `Rz` query the
supplied phase is half the rotation angle. -/
noncomputable def PhaseGate.eval [DecidableEq ι] (x : Fin N → ℝ) :
    PhaseGate N ι → Matrix ι ι ℂ
  | .fixed A => A
  | .query j kind bit => Matrix.diagonal fun i =>
      Complex.exp (Complex.I * ((kind.exponent (bit i) : ℂ) * (x j : ℂ)))

/-- The ordered matrix product of a word, written in multiplication order. -/
noncomputable def evalWord [Fintype ι] [DecidableEq ι]
    (word : List (PhaseGate N ι)) (x : Fin N → ℝ) : Matrix ι ι ℂ :=
  (word.map (PhaseGate.eval x)).prod

private abbrev Laurent (N : ℕ) := AddMonoidAlgebra ℂ (ExpVec N)

private noncomputable def character (k : ExpVec N) : Multiplicative (Fin N → ℝ) →* ℂ where
  toFun x := Complex.exp (Complex.I * ∑ j : Fin N, (k j : ℂ) * (x.toAdd j : ℂ))
  map_one' := by
    change Complex.exp (Complex.I * ∑ j : Fin N, (k j : ℂ) * (0 : ℂ)) = 1
    simp
  map_mul' x y := by
    change Complex.exp (Complex.I * ∑ j : Fin N, (k j : ℂ) * ((x.toAdd j + y.toAdd j : ℝ) : ℂ)) = _
    simp only [Complex.ofReal_add, mul_add, Finset.sum_add_distrib, Complex.exp_add]

/-- Distinct integer frequency vectors give distinct characters on real phase vectors. -/
private theorem character_injective : Function.Injective (character (N := N)) := by
  classical
  intro a b h
  funext j
  by_contra hne
  let t : ℝ := Real.pi / ((a j : ℝ) - (b j : ℝ))
  let x : Fin N → ℝ := fun k => if k = j then t else 0
  have hvalue := DFunLike.congr_fun h (Multiplicative.ofAdd x)
  have hsum (k : ExpVec N) : (∑ i : Fin N, (k i : ℂ) * (x i : ℂ)) = (k j : ℂ) * (t : ℂ) := by
    simp [x, apply_ite, Finset.sum_ite_eq']
  change Complex.exp (Complex.I * ∑ i : Fin N, (a i : ℂ) * (x i : ℂ)) =
    Complex.exp (Complex.I * ∑ i : Fin N, (b i : ℂ) * (x i : ℂ)) at hvalue
  rw [hsum, hsum] at hvalue
  have hcancel : ((a j : ℂ) - (b j : ℂ)) * (t : ℂ) = (Real.pi : ℂ) := by
    have hd : (a j : ℝ) - (b j : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have ht : ((a j : ℝ) - (b j : ℝ)) * t = Real.pi := mul_div_cancel₀ Real.pi hd
    exact_mod_cast ht
  have hphase : Complex.I * ((a j : ℂ) * (t : ℂ)) -
      Complex.I * ((b j : ℂ) * (t : ℂ)) = (Real.pi : ℂ) * Complex.I := by
    rw [← hcancel]
    ring
  have hone := congrArg Complex.exp hphase
  rw [Complex.exp_sub, hvalue, div_self (Complex.exp_ne_zero _), Complex.exp_pi_mul_I] at hone
  norm_num at hone

/-- Evaluation of a Laurent polynomial on the full-angle phase variables. -/
noncomputable def evalLaurent (P : TrigPoly N) (x : Fin N → ℝ) : ℂ :=
  P.sum fun k c => c * Complex.exp (Complex.I * ∑ j : Fin N, (k j : ℂ) * (x j : ℂ))

/-- Full-angle evaluation determines the entire finitely supported coefficient vector. -/
theorem eval_laurent_injective : Function.Injective (evalLaurent (N := N)) := by
  have h := (linearIndependent_monoidHom (Multiplicative (Fin N → ℝ)) ℂ).comp
    character character_injective
  intro P Q he
  apply h
  funext x
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply]
  exact congrFun he x.toAdd

/-- Full-angle evaluation agrees with the public half-angle evaluation at doubled angles. -/
theorem eval_laurent_eq_eval_double (P : TrigPoly N) (x : Fin N → ℝ) :
    evalLaurent P x = P.eval (fun j => 2 * x j) := by
  classical
  unfold evalLaurent Finsupp.sum TrigPoly.eval
  refine Finset.sum_congr rfl fun k _ => ?_
  change P k * Complex.exp (Complex.I * ∑ j : Fin N, (k j : ℂ) * (x j : ℂ)) = _
  congr 2
  have hs : (∑ j : Fin N, (k j : ℂ) * ((2 * x j : ℝ) : ℂ)) =
      (∑ j : Fin N, (k j : ℂ) * (x j : ℂ)) * 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hs]
  ring

private noncomputable def evaluate (x : Fin N → ℝ) : Laurent N →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (ExpVec N) {
    toFun k := character k.toAdd (Multiplicative.ofAdd x)
    map_one' := by simp [character]
    map_mul' k l := by
      change Complex.exp (Complex.I * ∑ j : Fin N,
        ((k.toAdd j + l.toAdd j : ℤ) : ℂ) * (x j : ℂ)) = _
      simp [character, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add, Complex.exp_add] }

private noncomputable def symbolicGate [DecidableEq ι] : PhaseGate N ι → Matrix ι ι (Laurent N)
  | .fixed A => A.map (AddMonoidAlgebra.single 0)
  | .query j kind bit => Matrix.diagonal fun i =>
      AddMonoidAlgebra.single (fun k => if k = j then kind.exponent (bit i) else 0) 1

/-- Evaluating one symbolic gate applies its constant entries or its query phases. -/
private theorem evaluate_symbolic_gate [DecidableEq ι] (g : PhaseGate N ι) (x : Fin N → ℝ) :
    (symbolicGate g).map (evaluate x) = g.eval x := by
  classical
  cases g with
  | fixed A =>
    ext i k
    simp [symbolicGate, PhaseGate.eval, Matrix.map_apply, evaluate, character]
  | query j kind bit =>
    ext i k
    by_cases hik : i = k
    · subst k
      simp [symbolicGate, Matrix.map_apply, PhaseGate.eval, evaluate, character,
        apply_ite, ite_mul, Finset.sum_ite_eq']
    · simp [symbolicGate, PhaseGate.eval, Matrix.map_apply, Matrix.diagonal_apply_ne _ hik]

private noncomputable def symbolicWord [Fintype ι] [DecidableEq ι]
    (word : List (PhaseGate N ι)) : Matrix ι ι (Laurent N) :=
  (word.map symbolicGate).prod

/-- Evaluation commutes with the ordered matrix product. -/
private theorem evaluate_symbolic_word [Fintype ι] [DecidableEq ι]
    (word : List (PhaseGate N ι)) (x : Fin N → ℝ) :
    (symbolicWord word).map (evaluate x) = evalWord word x := by
  change (evaluate x).toRingHom.mapMatrix (symbolicWord word) = evalWord word x
  unfold symbolicWord evalWord
  rw [map_list_prod]
  simp [List.map_map, Function.comp_def, evaluate_symbolic_gate,
    RingHom.mapMatrix_apply]

private def InQueryRange (word : List (PhaseGate N ι)) (n : ExpVec N) : Prop :=
  ∀ j, -(queryCount word j .rz : ℤ) - queryCount word j .inverse ≤ n j ∧
    n j ≤ (queryCount word j .rz : ℤ) + queryCount word j .forward ∧
    (queryCount word j .forward = 0 → queryCount word j .inverse = 0 →
      Even (n j - (queryCount word j .rz : ℤ)))

/-- Every supported frequency of a single gate lies within its query range. -/
private theorem gate_range [DecidableEq ι] (g : PhaseGate N ι) (i k : ι) {n : ExpVec N}
    (hn : n ∈ (symbolicGate g i k).coeff.support) : InQueryRange [g] n := by
  classical
  cases g with
  | fixed A =>
    change n ∈ (Finsupp.single 0 (A i k)).support at hn
    have he : n = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hn)
    subst n
    simp [InQueryRange, queryCount]
  | query j kind bit =>
    by_cases hik : i = k
    · subst k
      have he : n = (fun w => if w = j then kind.exponent (bit i) else 0) := by
        simpa [symbolicGate] using hn
      subst n
      intro w
      by_cases hjw : j = w
      · subst w
        cases kind <;> cases hb : bit i <;>
          norm_num [queryCount, QueryKind.exponent, hb, even_iff_two_dvd]
      · simp [queryCount, hjw, Ne.symm hjw]
    · simp [symbolicGate, Matrix.diagonal_apply_ne _ hik] at hn

/-- Adding a gate frequency adds the query budgets and preserves the half-angle parity rule. -/
private theorem range_cons (g : PhaseGate N ι) (word : List (PhaseGate N ι))
    {a b : ExpVec N} (ha : InQueryRange [g] a) (hb : InQueryRange word b) :
    InQueryRange (g :: word) (a + b) := by
  intro j
  obtain ⟨al, au, ap⟩ := ha j
  obtain ⟨bl, bu, bp⟩ := hb j
  have hcount (kind : QueryKind) :
      queryCount (g :: word) j kind = queryCount [g] j kind + queryCount word j kind := by
    cases g <;> simp [queryCount]
  simp only [hcount, Nat.cast_add, Pi.add_apply]
  refine ⟨by omega, by omega, ?_⟩
  intro hp hm
  have hs := (ap (by omega) (by omega)).add (bp (by omega) (by omega))
  convert hs using 1
  ring

/-- Each nonzero coefficient of a word comes from frequencies of its actual matrix factors. -/
private theorem word_range [Fintype ι] [DecidableEq ι] (word : List (PhaseGate N ι))
    (i k : ι) {n : ExpVec N} (hn : n ∈ (symbolicWord word i k).coeff.support) :
    InQueryRange word n := by
  classical
  induction word generalizing i k n with
  | nil =>
    by_cases hik : i = k
    · subst k
      have he : n = 0 := by simpa [symbolicWord] using hn
      subst n
      simp [InQueryRange, queryCount]
    · simp [symbolicWord, Matrix.one_apply_ne hik] at hn
  | cons g word ih =>
    simp only [symbolicWord, List.map_cons, List.prod_cons, Matrix.mul_apply] at hn
    rw [AddMonoidAlgebra.coeff_sum] at hn
    obtain ⟨p, _, hp⟩ := Finsupp.mem_support_finsetSum n hn
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hp)
    exact range_cons g word (gate_range g i p ha) (ih p k hb)

/-- Every nonzero coefficient of a polynomial realized by a matrix entry lies in the
word's per-variable query interval. If a coordinate uses only `Rz` queries, its
exponents have the parity of that coordinate's query count. Mixed words are allowed. -/
theorem support_of_phase_word [Fintype ι] [DecidableEq ι] (word : List (PhaseGate N ι))
    (i k : ι) (P : TrigPoly N) (h : ∀ x, evalLaurent P x = evalWord word x i k)
    {n : ExpVec N} (hn : n ∈ P.support) (j : Fin N) :
    -(queryCount word j .rz : ℤ) - queryCount word j .inverse ≤ n j ∧
    n j ≤ (queryCount word j .rz : ℤ) + queryCount word j .forward ∧
    (queryCount word j .forward = 0 → queryCount word j .inverse = 0 →
      Even (n j - (queryCount word j .rz : ℤ))) := by
  have hP : P = (symbolicWord word i k).coeff := by
    apply eval_laurent_injective
    funext x
    rw [h x, ← evaluate_symbolic_word word x]
    rw [Matrix.map_apply, evaluate, AddMonoidAlgebra.lift_apply]
    rfl
  exact word_range word i k (hP ▸ hn) j

/-- The degree and parity bounds of Proposition 4 for a word of fixed gates and `Rz`
queries. Exact pointwise simulation is required at every tuple of rotation angles. -/
theorem rz_query_degree_and_parity [Fintype ι] [DecidableEq ι]
    (word : List (PhaseGate N ι)) (i k : ι) (P : TrigPoly N)
    (hforward : ∀ j, queryCount word j .forward = 0)
    (hinverse : ∀ j, queryCount word j .inverse = 0)
    (h : ∀ x, P.eval x = evalWord word (fun j => x j / 2) i k) :
    (∀ j, P.degree j ≤ queryCount word j .rz) ∧
    P.Parity (fun j => (queryCount word j .rz : ℤ)) := by
  have he (x : Fin N → ℝ) : evalLaurent P x = evalWord word x i k := by
    rw [eval_laurent_eq_eval_double, h]
    congr 1
    funext j
    ring
  refine ⟨fun j => Finset.sup_le fun n hn => ?_, fun n hn j => ?_⟩
  · obtain ⟨hl, hu, _⟩ := support_of_phase_word word i k P he hn j
    simp [hforward j, hinverse j] at hl hu
    omega
  · exact (support_of_phase_word word i k P he hn j).2.2 (hforward j) (hinverse j)

/-- The directional degree of a Laurent polynomial, truncated at zero when its
support has no exponent of the specified sign. -/
noncomputable def directionalDegree (P : TrigPoly N) (j : Fin N) (inverse : Bool) : ℕ :=
  P.support.sup fun n => (if inverse then -n j else n j).toNat

/-- The forward and inverse degree bounds of Proposition 7 at scalar-unitary inputs.
The two counts are independent and apply to any circuit realizing the polynomial on
all scalar phases. -/
theorem controlled_query_directional_degrees [Fintype ι] [DecidableEq ι]
    (word : List (PhaseGate N ι)) (i k : ι) (P : TrigPoly N)
    (hrz : ∀ j, queryCount word j .rz = 0)
    (h : ∀ x, evalLaurent P x = evalWord word x i k) (j : Fin N) :
    directionalDegree P j false ≤ queryCount word j .forward ∧
    directionalDegree P j true ≤ queryCount word j .inverse := by
  constructor <;> refine Finset.sup_le fun n hn => ?_ <;>
    obtain ⟨hl, hu, _⟩ := support_of_phase_word word i k P h hn j <;>
    simp [hrz j] at hl hu <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

end Qatlib.Papers.SignalJing26
