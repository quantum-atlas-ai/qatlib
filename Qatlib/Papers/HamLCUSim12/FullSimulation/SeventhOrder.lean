/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.HamLCUSim12.FullSimulation.ShiftedSuzuki

@[expose] public section

/-!
# A seventh-order defect of the original multiproduct on one qubit

For `k = χ = 2`, take the three Hermitian summands `2X, 2Z, −2(X+Z)` in this
order and the nodes `1, 2, N` for any integer `N ≥ 4`. The total Hamiltonian
is zero. The individual summands do not commute. We use the recursive Suzuki
word itself and the coefficients in [ChildsWiebe2012], Eqs. (15)–(17).

The fourth and seventh derivatives of the symmetric base word are calculated
by the binomial product rule over integers, then transferred to the complex
Taylor coefficients. At the next Suzuki level the seventh coefficient survives.
Each node contributes its inverse sixth power to this term. Their weighted sum
is `1/(4N²)`. An operator-norm bound on the eighth-order remainder certifies
the violation on a full interval of small positive times.

This concerns Lemmas 4 and 8 in arXiv:1202.5822v1. The hypotheses of the conditional
moment theorems and the coefficients of `shiftedSuzuki` are distinct from this
choice. The comparison fixes all data except the weights. It leaves the choice of retry
protocol and the cost of a full simulation open.

## References

* [Childs and Wiebe, 2012][ChildsWiebe2012], pp. 4–6 and 8–10.
-/

set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.HamLCUSim12.Multiproduct
open Qatlib.Papers.HamLCUSim12.MultiproductFormula
open Qatlib.Papers.HamLCUSim12.TaylorBounds
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Papers.CommutLCHS26.MainResults.SubdivisionPolynomial
open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Qatlib.Papers.HamLCUSim12.SeventhOrder

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ## Multiplication and scaling of the first eight coefficients -/

private theorem convolution (A B : List (Matrix I I ℂ)) (n : ℕ) :
    suzukiSeries (A++B) n =
      ∑ i ∈ Finset.range (n+1), suzukiSeries A i * suzukiSeries B (n-i) := by
  have he := congrArg (PowerSeries.coeff n) (wordSeries_append A B)
  simpa only [PowerSeries.coeff_mul, wordSeries, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using he

private def stretch (c : ℝ) (A : List (Matrix I I ℂ)) := A.map (fun X => c • X)

private theorem scalar (c : ℝ) (A : List (Matrix I I ℂ)) (n : ℕ) :
    suzukiSeries (stretch c A) n = c^n • suzukiSeries A n := by
  unfold stretch
  induction A generalizing n with
  | nil => cases n <;> simp [suzukiSeries]
  | cons X A ih =>
    rw [List.map_cons, suzukiSeries, suzukiSeries, Finset.smul_sum]
    apply Finset.sum_congr rfl
    rintro ⟨i, j⟩ hij
    have h : i+j=n := Finset.mem_antidiagonal.mp hij
    dsimp
    rw [ih, smul_pow, smul_comm _ (c^i), Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← pow_add, h]

private structure Sparse (A : List (Matrix I I ℂ)) : Prop where
  h1 : suzukiSeries A 1 = 0
  h2 : suzukiSeries A 2 = 0
  h4 : suzukiSeries A 4 = 0

variable {A B : List (Matrix I I ℂ)}

private theorem scaled (h : Sparse A) (c : ℝ) : Sparse (stretch c A) :=
  ⟨by rw [scalar, h.h1, smul_zero], by rw [scalar, h.h2, smul_zero], by rw [scalar, h.h4, smul_zero]⟩

private theorem append (ha : Sparse A) (hb : Sparse B) : Sparse (A++B) := by
  constructor <;> rw [convolution] <;>
    norm_num [Finset.sum_range_succ, ha.h1, ha.h2, ha.h4, hb.h1, hb.h2, hb.h4]

private theorem seventh (ha : Sparse A) (hb : Sparse B) :
    suzukiSeries (A++B) 7 = suzukiSeries A 7 + suzukiSeries B 7 := by
  rw [convolution]
  norm_num [Finset.sum_range_succ, ha.h1, ha.h2, ha.h4, hb.h1, hb.h2, hb.h4, add_comm]

private theorem fifth (ha : Sparse A) (hb : Sparse B) :
    suzukiSeries (A++B) 5 = suzukiSeries A 5 + suzukiSeries B 5 := by
  rw [convolution]
  norm_num [Finset.sum_range_succ, ha.h1, ha.h2, hb.h1, hb.h2, add_comm]

/-! ## Exact integer derivatives of the symmetric six-factor word -/

private abbrev Quad := ℤ × ℤ × ℤ × ℤ
private def O : Quad := (0, 0, 0, 0)
private def E : Quad := (1, 0, 0, 1)
private def X : Quad := (0, 1, 1, 0)
private def Z : Quad := (1, 0, 0, -1)
private def C : Quad := (-1, -1, -1, 1)

private def matrix : Quad → Operator 2
  | (a, b, c, d) => !![a, b;c, d]
private def mul : Quad → Quad → Quad
  | (a, b, c, d), (e, f, g, h) => (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)
private def plus : Quad → Quad → Quad
  | (a, b, c, d), (e, f, g, h) => (a+e, b+f, c+g, d+h)
private def times (n : ℕ) : Quad → Quad
  | (a, b, c, d) => (n*a, n*b, n*c, n*d)
private def power (A : Quad) : ℕ → Quad
  | 0 => E
  | n+1 => mul (power A n) A
private def sum (f : ℕ → Quad) : ℕ → Quad
  | 0 => O
  | n+1 => plus (sum f n) (f n)

/-- Binomial rule for the nth derivative of a noncommutative product of
exponentials. Stripping the common phase leaves four integer entries. -/
private def jet : List Quad → ℕ → Quad
  | [], 0 => E
  | [], _+1 => O
  | A::xs, n =>
    sum (fun i => times (n.choose i) (mul (power A i) (jet xs (n-i)))) (n+1)

private def palindrome : List Quad := [X, Z, C, C, Z, X]

private theorem degree4 : jet palindrome 4 = O := by decide +kernel
set_option maxHeartbeats 760000 in
private theorem degree7 : jet palindrome 7 = (8960, 29568, 29568, -8960) := by decide +kernel

private theorem zero_mat : matrix O = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matrix, O]

private theorem one_mat : matrix E = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matrix, E, Matrix.one_apply]

private theorem add_mat (A B : Quad) : matrix (plus A B) = matrix A + matrix B := by
  rcases A with ⟨a, b, c, d⟩
  rcases B with ⟨e, f, g, h⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [plus, matrix]

private theorem mul_mat (A B : Quad) : matrix (mul A B) = matrix A * matrix B := by
  rcases A with ⟨a, b, c, d⟩
  rcases B with ⟨e, f, g, h⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul, matrix, Matrix.mul_apply, Fin.sum_univ_two]

private theorem scalar_mat (A : Quad) (n : ℕ) : matrix (times n A) = (n:ℂ) • matrix A := by
  rcases A with ⟨a, b, c, d⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix, times, Matrix.smul_apply]

private theorem pow_mat (A : Quad) (n : ℕ) : matrix (power A n) = matrix A ^ n := by
  induction n with
  | zero => rw [power, one_mat, pow_zero]
  | succ m ih => rw [power, mul_mat, ih, pow_succ]

private theorem sum_mat (f : ℕ → Quad) (n : ℕ) :
    matrix (sum f n) = ∑ i ∈ Finset.range n, matrix (f i) := by
  induction n with
  | zero => simp [sum, zero_mat]
  | succ m ih => rw [sum, add_mat, ih, Finset.sum_range_succ]

/-! ## Restoring the imaginary phase and factorials -/

private def twist (A : Quad) := (-Complex.I) • matrix A
private def prefactor (n : ℕ) := (-Complex.I)^n / (n.factorial:ℂ)

private theorem phase {n i : ℕ} (h : i ≤ n) :
    ((i.factorial:ℂ)⁻¹ * (-Complex.I)^i)*prefactor (n-i) =
      prefactor n * (n.choose i:ℂ) := by
  have eq : (n.choose i:ℂ)*i.factorial*(n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have h₀ : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have h₁ : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  have h₂ : ((n-i).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n-i)).ne'
  unfold prefactor
  field_simp
  rw [← pow_add, Nat.add_sub_of_le h]
  rw [← eq]
  ring

/-- The integer calculation computes the actual coefficient after multiplying
by `(−i)^n/n!` and embedding entries in the complex numbers. -/
private theorem corresponds (xs : List Quad) (n : ℕ) :
    suzukiSeries (xs.map twist) n = prefactor n • matrix (jet xs n) := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => simp [jet, one_mat, prefactor]
    | succ n => simp [jet, zero_mat]
  | cons A xs ih =>
    rw [List.map_cons, suzukiSeries, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      jet, sum_mat, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    dsimp only
    rw [ih, scalar_mat, mul_mat, pow_mat, twist, smul_pow, ← Complex.coe_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast, smul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, phase h, smul_smul]

private theorem base_transition : suzukiSeries (palindrome.map twist) 7 1 0 ≠ 0 := by
  rw [corresponds, degree7]
  norm_num [prefactor, matrix, Matrix.smul_apply, Nat.factorial]

/-! ## Symmetry and subdivision of the fourth-order word -/

/-- Reverse symmetry eliminates the sixth coefficient when the first four
nonconstant coefficients vanish. -/
private theorem sixth (hA : Sparse A) (h3 : suzukiSeries A 3 = 0) (hr : A.reverse = A) :
    suzukiSeries A 6 = 0 := by
  have he : wordSeries (stretch (-1) A ++ A) = 1 := by
    rw [wordSeries_append]
    simpa only [hr, stretch, neg_one_smul] using wordSeries_reverse_inverse A
  have hh := congrArg (PowerSeries.coeff 6) he
  rw [wordSeries, PowerSeries.coeff_mk, convolution] at hh
  norm_num [Finset.sum_range_succ, scalar, hA.h1, hA.h2, hA.h4, h3] at hh
  ext i j
  exact add_self_eq_zero.mp (congrFun (congrFun hh i) j)

private theorem rep (hA : Sparse A) (h3 : suzukiSeries A 3 = 0) (h6 : suzukiSeries A 6 = 0) (n : ℕ) :
    let w := (List.replicate n A).flatten
    Sparse w ∧ suzukiSeries w 3 = 0 ∧ suzukiSeries w 6 = 0 ∧
      suzukiSeries w 5 = (n:ℝ) • suzukiSeries A 5 ∧
      suzukiSeries w 7 = (n:ℝ) • suzukiSeries A 7 := by
  induction n with
  | zero => simp [Sparse.mk (A:=[]) rfl rfl rfl]
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    obtain ⟨hw, h₃, h₆, h₅, h₇⟩ := ih
    refine ⟨append hA hw, ?_, ?_, ?_, ?_⟩
    · rw [convolution]
      norm_num [Finset.sum_range_succ, hA.h1, hA.h2, h3, h₃]
    · rw [convolution]
      norm_num [Finset.sum_range_succ, hA.h1, hA.h2, hA.h4, h3, h6, h₆, hw.h1]
    · rw [fifth hA hw, h₅, Nat.cast_succ, add_smul, one_smul, add_comm]
    rw [seventh hA hw, h₇, Nat.cast_succ, add_smul, one_smul, add_comm]

private theorem scaled_node (hA : Sparse A) (h3 : suzukiSeries A 3 = 0) (h6 : suzukiSeries A 6 = 0)
    {n : ℕ} (hn : 0 < n) :
    let w := nodeGenerators A n
    Sparse w ∧ suzukiSeries w 3 = 0 ∧ suzukiSeries w 6 = 0 ∧
      suzukiSeries w 5 = ((n:ℝ)^4)⁻¹ • suzukiSeries A 5 ∧
      suzukiSeries w 7 = ((n:ℝ)^6)⁻¹ • suzukiSeries A 7 := by
  obtain ⟨hw, h₃, h₆, h₅, h₇⟩ := rep hA h3 h6 n
  let w := (List.replicate n A).flatten
  change Sparse (stretch (n:ℝ)⁻¹ w) ∧ _
  have hh (j : ℕ) : (↑n:ℝ)⁻¹^(j+1)*n = ((n:ℝ)^j)⁻¹ := by
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, inv_pow]
  refine ⟨scaled hw _, ?_, ?_, ?_, ?_⟩
  · exact (scalar _ _ _).trans (by rw [h₃, smul_zero])
  · exact (scalar _ _ _).trans (by rw [h₆, smul_zero])
  · exact (scalar _ _ _).trans (by rw [h₅, smul_smul, hh 4])
  exact (scalar _ _ _).trans (by rw [h₇, smul_smul, hh 6])

/-! ## A fixed decomposition of the zero Hamiltonian -/

/-- The ordered list of the three Hamiltonian summands, each on one qubit. -/
def hamiltonians : List (Operator 2) :=
  [!![0, 2; 2, 0], !![2, 0; 0, -2], !![-2, -2; -2, 2]]

private theorem terms_eq : hamiltonians = [2 • matrix X, 2 • matrix Z, 2 • matrix C] := by
  simp only [hamiltonians, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [matrix, X, Z, C, two_smul]

/-- Multiplication by −i converts the Hermitian terms to evolution generators. -/
def generators : List (Operator 2) := hamiltonians.map (fun A => (-Complex.I) • A)
private def base := recursiveSuzukiGenerators generators 0
private def high := recursiveSuzukiGenerators generators 1

/-- The three summands are Hermitian and add to zero. -/
theorem input_constraints : hamiltonians.length = 3 ∧ (∀ A ∈ hamiltonians, A.IsHermitian) ∧ hamiltonians.sum = 0 := by
  rw [terms_eq]
  refine ⟨rfl, ?_, ?_⟩
  · intro A h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl <;> unfold Matrix.IsHermitian <;> ext i j <;>
      fin_cases i <;> fin_cases j <;> norm_num [matrix, X, Z, C, conjTranspose_apply, two_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matrix, X, Z, C, two_smul]

private theorem cancellation : generators.sum = 0 := by
  rw [generators, ← List.smul_sum, input_constraints.2.2, smul_zero]

/-- All three evolution generators are skew-Hermitian. -/
theorem skew_generators : ∀ A ∈ generators, Aᴴ = -A := by
  intro A hA
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
  rw [conjTranspose_smul, (input_constraints.2.1 _ hB).eq]
  simp

private theorem shape : base = palindrome.map twist := by
  have he (M : Quad) : (1/2:ℝ) • ((-Complex.I) • (2 • matrix M)) = twist M := by
    rw [smul_comm, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
    norm_num [twist]
  simp only [base, recursiveSuzukiGenerators, generators, terms_eq, palindrome, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, he]

private theorem zero_low (s n : ℕ) (hn : n ≤ 2*(s+1)) (hp : 0 < n) :
    suzukiSeries (recursiveSuzukiGenerators generators s) n = 0 := by
  rw [recursive_suzuki_all_even_order_coefficients _ _ _ _ hn, cancellation,
    zero_pow hp.ne', smul_zero]

private theorem sparse_base : Sparse base := by
  refine ⟨zero_low 0 1 (by decide) (by decide), zero_low 0 2 (by decide) (by decide), ?_⟩
  rw [shape, corresponds, degree4, zero_mat, smul_zero]

private theorem sparse_high : Sparse high :=
  ⟨zero_low 1 1 (by decide) (by decide), zero_low 1 2 (by decide) (by decide),
    zero_low 1 4 (by decide) (by decide)⟩

/-- The Suzuki cancellation at degree three does not extend to degree seven. -/
private theorem factor_negative :
    let u := recursiveSuzukiScale 0
    4*u^7 + (1-4*u)^7 < 0 := by
  intro u
  have hk : 4*u^3 + (1-4*u)^3 = 0 := recursiveSuzukiScale_order_condition 0
  have hp : 0 < u := lt_trans (by norm_num) (recursiveSuzukiScale_bounds _).1
  have ht : u < 4*u-1 := by
    by_contra! h
    have hx := pow_le_pow_left₀ (show 0 ≤ 4*u-1 by linarith [(recursiveSuzukiScale_bounds 0).1])
      h 3
    nlinarith [pow_pos hp 3]
  have hv := pow_lt_pow_left₀ ht hp.le (by decide : 4 ≠ 0)
  have he : 4*u^7+(1-4*u)^7 = 4*u^3*(u^4-(4*u-1)^4) := by
    linear_combination (1-4*u)^4 * hk
  rw [he]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hv)

/-- The seventh coefficient has a nonzero transition between distinct basis states.
In particular this leading error cannot be absorbed into a global phase. -/
theorem seventh_transition : suzukiSeries (recursiveSuzukiGenerators generators 1) 7 1 0 ≠ 0 := by
  change suzukiSeries high 7 1 0 ≠ 0
  let u := recursiveSuzukiScale 0
  let A := stretch u base
  let B := stretch (1-4*u) base
  have ha : Sparse A := scaled sparse_base u
  have hb : Sparse B := scaled sparse_base _
  have he : suzukiSeries high 7 = (4*u^7+(1-4*u)^7) • suzukiSeries base 7 := by
    change suzukiSeries (A++A++B++A++A) 7 = _
    rw [seventh (append (append (append ha ha) hb) ha) ha, seventh (append (append ha ha) hb) ha,
      seventh (append ha ha) hb, seventh ha ha]
    unfold A B
    rw [scalar, scalar]
    module
  rw [he, shape, Matrix.smul_apply]
  exact smul_ne_zero factor_negative.ne base_transition

/-- The degree-seven Taylor coefficient of the fourth-order recursive Suzuki word is nonzero. -/
theorem seventh_nonzero : suzukiSeries (recursiveSuzukiGenerators generators 1) 7 ≠ 0 := by
  intro he
  exact seventh_transition (by rw [he]; rfl)

/-! ## Expansion of the actual node words with a bounded remainder -/

private def remainder (A : List (Matrix I I ℂ)) (n : ℕ) := Real.exp (suzukiMass A) * suzukiMass A ^ n

private theorem remainder_nonneg (A : List (Matrix I I ℂ)) (n : ℕ) : 0 ≤ remainder A n :=
  mul_nonneg (Real.exp_pos _).le (pow_nonneg (general_trotter_mass_nonneg A) _)

private theorem remainder_bound (A : List (Matrix I I ℂ)) (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    ‖suzukiExponentialWord A t - ∑ j ∈ Finset.range n, t^j • suzukiSeries A j‖ ≤
      remainder A n * |t|^n := by
  have hm := general_trotter_mass_nonneg A
  apply (general_trotter_taylor_tail A t n).trans
  refine (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos n)).trans ?_
  have he := Real.exp_le_exp.mpr (mul_le_of_le_one_left hm ht)
  rw [mul_pow, remainder, mul_assoc]
  rw [mul_comm (suzukiMass A ^ n)]
  exact mul_le_mul_of_nonneg_right he (by positivity)

/-- The single-step error meets the required fifth-order estimate at zero. -/
theorem step_order_five : trotterOrder (fun t => suzukiStep generators 1 t - NormedSpace.exp (t • generators.sum)) 5 := by
  refine ⟨remainder high 5+1, 1, by linarith [remainder_nonneg high 5], by norm_num, ?_⟩
  intro t ht
  have eq : ∑ j ∈ Finset.range 5, t^j • suzukiSeries high j = NormedSpace.exp (t • generators.sum) := by
    have hh : suzukiSeries high 3 = 0 := zero_low 1 3 (by decide) (by decide)
    norm_num [Finset.sum_range_succ, sparse_high.h1, sparse_high.h2, sparse_high.h4, hh,
      cancellation]
  have hb := remainder_bound high 5 ht
  rw [eq] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private def D5 := suzukiSeries high 5
private def D7 := suzukiSeries high 7
private def approx (n : ℕ) (t : ℝ) :=
  (1:Operator 2) + (t^5/(n:ℝ)^4) • D5 + (t^7/(n:ℝ)^6) • D7

private theorem estimate {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : |t| ≤ 1) :
    ‖suzukiNode generators 1 n t - approx n t‖ ≤ remainder (nodeGenerators high n) 8 * |t|^8 := by
  have hh : suzukiSeries high 3 = 0 := zero_low 1 3 (by decide) (by decide)
  obtain ⟨hw, h₃, h₆, h₅, h₇⟩ := scaled_node sparse_high hh
    (sixth sparse_high hh (recursiveSuzukiGenerators_reverse generators 1)) hn
  have he : ∑ j ∈ Finset.range 8, t^j • suzukiSeries (nodeGenerators high n) j = approx n t := by
    norm_num [Finset.sum_range_succ, hw.h1, hw.h2, h₃, hw.h4, h₅, h₆, h₇, smul_smul, approx,
      D5, D7, div_eq_mul_inv]
  rw [suzukiNode_eq_scaled_word, ← he]
  exact remainder_bound _ _ ht

/-! ## The original weights on the three nodes -/

variable {N : ℕ}

/-- The node counts are positive, distinct and agree with Eq. (16) at γ = log(N)/3. -/
theorem node_conditions (h : 4 ≤ N) :
    (∀ q, 0 < multiproductSteps 2 N q) ∧ Function.Injective (multiproductSteps 2 N) ∧
    (∀ q, (multiproductSteps 2 N q:ℝ) = mNode 2 N q) ∧
      (multiproductSteps 2 N (Fin.last 2):ℝ) = Real.exp ((Real.log N / 3)*(2+1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q
    fin_cases q <;> simp [multiproductSteps]
    omega
  · intro i j he
    fin_cases i <;> fin_cases j <;> norm_num [multiproductSteps] at * <;> omega
  · intro q
    fin_cases q <;> norm_num [multiproductSteps, mNode]
  · rw [show Real.log N/3*(2+1) = Real.log N by ring, Real.exp_log (by positivity)]
    rfl

private theorem concrete (h : 4 ≤ N) :
    mCoeff 2 N = ![1/(3*((N:ℝ)^2-1)), -16/(3*((N:ℝ)^2-4)),
      (N:ℝ)^4/(((N:ℝ)^2-1)*((N:ℝ)^2-4))] := by
  have hn : (4:ℝ) ≤ N := by exact_mod_cast h
  have hp : 0 < (N:ℝ)^2-4 := by nlinarith
  have hq : 0 < (N:ℝ)^2-1 := by linarith
  funext i
  unfold mCoeff
  rw [Fin.prod_univ_three]
  fin_cases i <;> norm_num [mNode] <;> field_simp [show (1:ℝ)-N^2 ≠ 0 by linarith,
    show (4:ℝ)-N^2 ≠ 0 by linarith] <;> ring

/-- On nodes 1, 2, N with N ≥ 4 every original weight has absolute value at most two. -/
theorem weight_cap (h : 4 ≤ N) (q : Fin 3) : |mCoeff 2 N q| ≤ 2 := by
  have hn : (4:ℝ) ≤ N := by exact_mod_cast h
  have hsquare : 16 ≤ (N:ℝ)^2 := by nlinarith
  have hp : 0 < (N:ℝ)^2-4 := by linarith
  have hq : 0 < (N:ℝ)^2-1 := by linarith
  rw [concrete h]
  fin_cases q
  · change |1/(3*((N:ℝ)^2-1))| ≤ 2
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    linarith
  · change |-16/(3*((N:ℝ)^2-4))| ≤ 2
    rw [abs_div, abs_of_pos (by positivity : 0 < 3*((N:ℝ)^2-4)), abs_neg, abs_of_pos
      (by norm_num : (0:ℝ) < 16), div_le_iff₀ (by positivity)]
    linarith
  change |(N:ℝ)^4/(((N:ℝ)^2-1)*((N:ℝ)^2-4))| ≤ 2
  rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hsquare (sq_nonneg (N:ℝ))]

private theorem values (h : 4 ≤ N) :
    (∑ q, mCoeff 2 N q) = 1 ∧ (∑ q, mCoeff 2 N q / (multiproductSteps 2 N q:ℝ)^4) = 0 ∧
    (∑ q, mCoeff 2 N q / (multiproductSteps 2 N q:ℝ)^6) = 1/(4*N^2:ℝ) := by
  have hp : 0 < (N : ℝ) := by positivity
  have hsep : NodesDistinct 2 N := by
    intro q hq
    exact_mod_cast (show N ≠ q.val + 1 by omega)
  obtain ⟨hm, hz⟩ := multiproductMoment 2 N hp hsep
  refine ⟨hm, ?_, ?_⟩
  · simp only [(node_conditions h).2.2.1]
    exact hz 2 (by decide) le_rfl
  · simp only [(node_conditions h).2.2.1]
    have he := multiproduct_next_moment 2 N hp hsep
    refine he.trans ?_
    rw [Fin.prod_univ_three]
    norm_num [mNode]
    ring

/-! ## A nonzero seventh-order coefficient of the linear combination -/

private def lead (N : ℕ) := (1/(4*N^2:ℝ)) • D7
private def allowance (N : ℕ) := ∑ q, |mCoeff 2 N q| * remainder (nodeGenerators high (multiproductSteps 2 N q)) 8

/-- The original linear combination of the fourth-order Suzuki words minus the exact evolution. -/
def originalError (N : ℕ) (t : ℝ) :=
  multiproductOp generators 1 (mCoeff 2 N) (multiproductSteps 2 N) t - NormedSpace.exp (t • generators.sum)

/-- The error uses the coefficients of Eq. (17) and the node words of Definition 1. -/
theorem error_eq_definition (N : ℕ) (t : ℝ) :
    originalError N t =
      Definition1Formula.multiproductFormula 2 N (fun q => suzukiNode generators 1 (multiproductSteps 2 N q) t) -
      NormedSpace.exp (t • generators.sum) := by
  rw [originalError, multiproductOp_eq_def1]

private theorem allowance_nonneg (N : ℕ) : 0 ≤ allowance N :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (remainder_nonneg _ _)

private theorem lead_pos (h : 4 ≤ N) : 0 < ‖lead N‖ := by
  exact norm_pos_iff.mpr (smul_ne_zero (by positivity : (1/(4*N^2:ℝ)) ≠ 0) seventh_nonzero)

/-- The fifth-order terms cancel on the three nodes. The next moment is
nonzero and multiplies the same seventh-order matrix at every node. -/
private theorem center (h : 4 ≤ N) (t : ℝ) :
    (∑ q, mCoeff 2 N q • approx (multiproductSteps 2 N q) t) = NormedSpace.exp (t • generators.sum) + t^7 • lead N := by
  obtain ⟨h₀, h₄, h₆⟩ := values h
  have he (d j : ℕ) (A : Operator 2) :
      ∑ q, mCoeff 2 N q • ((t^d/(multiproductSteps 2 N q:ℝ)^j) • A) =
        t^d • ((∑ q, mCoeff 2 N q / (multiproductSteps 2 N q:ℝ)^j) • A) := by
    rw [Finset.sum_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [smul_smul, smul_smul]
    congr 1
    ring
  simp only [approx, smul_add, Finset.sum_add_distrib, he, ← Finset.sum_smul, h₀, h₄, h₆,
    zero_smul, smul_zero, add_zero, one_smul]
  rw [cancellation, smul_zero, NormedSpace.exp_zero, lead]

private theorem leading (h : 4 ≤ N) {t : ℝ} (ht : |t| ≤ 1) :
    ‖originalError N t - t^7 • lead N‖ ≤ allowance N * |t|^8 := by
  rw [originalError, sub_sub, ← center h t, multiproductOp, ← Finset.sum_sub_distrib, allowance,
    Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun q _ => ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (estimate ((node_conditions h).1 q) ht) (abs_nonneg _)

/-! ## Violations at arbitrarily small positive times -/

/-- Every input Hamiltonian has operator norm at most four. -/
theorem norm_bound : ∀ A ∈ hamiltonians, ‖A‖ ≤ 4 := by
  have hx : matrix X ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, matrix, X, Matrix.one_apply]
  have hz : matrix Z ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, matrix, Z, Matrix.one_apply]
  have hc : matrix C = -(matrix X + matrix Z) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [matrix, X, Z, C]
  have hx' : ‖matrix X‖ = 1 := CStarRing.norm_of_mem_unitary hx
  have hz' : ‖matrix Z‖ = 1 := CStarRing.norm_of_mem_unitary hz
  have hb : ‖matrix C‖ ≤ 2 := by
    rw [hc, norm_neg]
    exact (norm_add_le _ _).trans (by rw [hx', hz'];norm_num)
  intro A ha
  simp only [terms_eq, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl <;> rw [two_smul] <;> apply (norm_add_le _ _).trans <;> linarith

private def radius (N : ℕ) (c : ℝ) := min 1 (‖lead N‖ / (2*(allowance N+c+1)))

variable {c t : ℝ}

private theorem positive_radius (h : 4 ≤ N) (hc : 0 ≤ c) : 0 < radius N c := by
  have ht := allowance_nonneg N
  have hl := lead_pos h
  unfold radius
  positivity

private theorem fail (h : 4 ≤ N) (hc : 0 ≤ c) (ht : 0 < t) (hr : t ≤ radius N c) :
    c*t^9 < ‖originalError N t‖ := by
  obtain ⟨hu, hv⟩ := le_min_iff.mp hr
  have ha := allowance_nonneg N
  have hl := lead_pos h
  have he := leading h (show |t| ≤ 1 by rwa [abs_of_pos ht])
  have h₁ := (le_abs_self _).trans
    (abs_norm_sub_norm_le (t^7 • lead N) (originalError N t))
  rw [norm_smul, norm_pow, Real.norm_eq_abs, norm_sub_rev, abs_of_pos ht] at h₁
  rw [abs_of_pos ht] at he
  have h₂ := (le_div_iff₀ (by positivity)).mp hv
  have h₃ : c*t^2 + allowance N*t < ‖lead N‖ := by
    have hq : t^2 ≤ t := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hq hc]
  linarith only [mul_lt_mul_of_pos_left h₃ (pow_pos ht 7), h₁, he]

/-- For every integer terminal node N ≥ 4 the original error fails the ninth-order estimate. -/
theorem not_ninth_order (h : 4 ≤ N) : ¬ trotterOrder (originalError N) 9 := by
  rintro ⟨c, r, hc, hr, hb⟩
  let t := min r (radius N c)
  have ht : 0 < t := lt_min hr (positive_radius h hc.le)
  have hx := hb t (by rw [abs_of_pos ht]; exact min_le_left _ _)
  rw [abs_of_pos ht] at hx
  exact (fail h hc.le ht (min_le_right _ _)).not_ge hx

/-- The estimate (39) fails within the stated small-time region of Lemma 8.
The parameters are m = 3, h = 4 and k = 2. -/
theorem small_time_violation (h : 4 ≤ N) :
    ∃ t : ℝ, 0 < t ∧ 4*t ≤ 3*Real.log 2 / (4*3*2*(5/3)^(2-1)) ∧
      (2*3*(5/3)^(2-1)*4*t)^9 < ‖originalError N t‖ := by
  let c : ℝ := 2*3*(5/3)^(2-1)*4
  let r : ℝ := 3*Real.log 2 / (4*3*2*(5/3)^(2-1))
  have hr : 0 < r := by unfold r; have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity
  have hc : 0 < c := by unfold c;norm_num
  let t := min (r/4) (radius N (c^9))
  have ht : 0 < t := lt_min (by positivity) (positive_radius h (by positivity))
  refine ⟨t, ht, ?_, ?_⟩
  · change 4*t ≤ r
    linarith only [show t ≤ r/4 from min_le_left _ _]
  rw [mul_pow]
  exact fail h (by positivity : 0 ≤ c^9) ht (min_le_right _ _)

/-! ## Upper and lower bounds of seventh order -/

/-- For every fixed N ≥ 4 the error is bounded above by a constant times the seventh power. -/
theorem seventh_order (h : 4 ≤ N) : trotterOrder (originalError N) 7 := by
  let c := allowance N + ‖lead N‖
  have hc : 0 < c := add_pos_of_nonneg_of_pos (allowance_nonneg N) (lead_pos h)
  refine ⟨c, 1, hc, by norm_num, ?_⟩
  intro t ht
  have h₁ := leading h ht
  have h₂ := norm_add_le (originalError N t-t^7 • lead N) (t^7 • lead N)
  rw [sub_add_cancel, norm_smul, norm_pow, Real.norm_eq_abs] at h₂
  have h₃ := pow_le_pow_of_le_one (abs_nonneg t) ht (by decide : 7 ≤ 8)
  unfold c
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left h₃ (allowance_nonneg N)]

private theorem lower (h : 4 ≤ N) {t : ℝ} (ht : 0 < t) (hr : t ≤ radius N 0) :
    (‖lead N‖/2)*t^7 ≤ ‖originalError N t‖ := by
  obtain ⟨hu, hv⟩ := le_min_iff.mp hr
  have ha := allowance_nonneg N
  have h₁ := leading h (show |t| ≤ 1 by rwa [abs_of_pos ht])
  have h₂ := (le_abs_self _).trans
    (abs_norm_sub_norm_le (t^7 • lead N) (originalError N t))
  rw [norm_smul, norm_pow, Real.norm_eq_abs, norm_sub_rev, abs_of_pos ht] at h₂
  rw [abs_of_pos ht] at h₁
  have hh := (le_div_iff₀ (by positivity)).mp hv
  have h₃ : allowance N * t ≤ ‖lead N‖/2 := by linarith
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ t^7)]

/-- The complete counterexample with the input data, symmetric fourth-order base
integrator, integer nodes, weight cap and small-time violation. The seventh-order error
contradicts the order nine asserted by Lemma 4 at k = χ = 2. -/
theorem counterexample (h : 4 ≤ N) :
    hamiltonians.length = 3 ∧ (∀ A ∈ hamiltonians, A.IsHermitian ∧ ‖A‖ ≤ 4) ∧ hamiltonians.sum = 0 ∧
    (∀ t, suzukiStep generators 1 (-t) * suzukiStep generators 1 t = 1) ∧
    trotterOrder (fun t => suzukiStep generators 1 t - NormedSpace.exp (t • generators.sum)) 5 ∧
    (∀ i, (multiproductSteps 2 N i:ℝ) = mNode 2 N i ∧ |mCoeff 2 N i| ≤ 2) ∧
    (multiproductSteps 2 N (Fin.last 2):ℝ) = Real.exp ((Real.log N / 3)*(2+1)) ∧
    trotterOrder (originalError N) 7 ∧ ¬ trotterOrder (originalError N) 9 ∧
    (∃ t : ℝ, 0 < t ∧ 4*t ≤ 3*Real.log 2 / (4*3*2*(5/3)^(2-1)) ∧
      (2*3*(5/3)^(2-1)*4*t)^9 < ‖originalError N t‖) :=
  ⟨input_constraints.1, fun A ha => ⟨input_constraints.2.1 A ha, norm_bound A ha⟩, input_constraints.2.2,
    suzukiStep_neg_time generators 1, step_order_five, fun i => ⟨(node_conditions h).2.2.1 i, weight_cap h i⟩,
    (node_conditions h).2.2.2, seventh_order h, not_ninth_order h, small_time_violation h⟩

/-- For any proposed ninth-order constant the error exceeds the proposed bound
throughout a sufficiently small right-hand interval. -/
theorem no_ninth_order_on_right (h : 4 ≤ N) (c : ℝ) (hc : 0 ≤ c) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r → c * t ^ 9 < ‖originalError N t‖ :=
  ⟨radius N c, positive_radius h hc, fun _ ht hr => fail h hc ht hr⟩

/-- The leading term has coefficient `1/(4N²)` times the seventh Taylor coefficient
of the fourth-order Suzuki word. The norm lower bound on a right-hand interval
makes the order seven precise. -/
theorem leading_error (h : 4 ≤ N) :
    let D := (1 / (4 * N ^ 2 : ℝ)) • suzukiSeries (recursiveSuzukiGenerators generators 1) 7
    0 < ‖D‖ ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 →
      ‖originalError N t - t ^ 7 • D‖ ≤ C * |t| ^ 8) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r → ‖D‖ / 2 * t ^ 7 ≤ ‖originalError N t‖ :=
  ⟨lead_pos h, ⟨allowance N, allowance_nonneg N, fun _ ht => leading h ht⟩,
    ⟨radius N 0, positive_radius h le_rfl, fun _ ht hr => lower h ht hr⟩⟩

private theorem mass_bound : suzukiMass generators ≤ 12 := by
  have aux (L : List (Operator 2)) (hb : ∀ A ∈ L, ‖A‖ ≤ 4) :
      suzukiMass (L.map (fun A => (-Complex.I) • A)) ≤ L.length * (4 : ℝ) := by
    induction L with
    | nil => simp [suzukiMass]
    | cons A L ih =>
      have hx := hb A (List.mem_cons_self ..)
      have hy := ih (fun B hB => hb B (List.mem_cons_of_mem A hB))
      simp only [suzukiMass, List.map_cons, List.sum_cons, norm_smul, norm_neg,
        Complex.norm_I, one_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
      exact (add_le_add hx hy).trans_eq (by ring)
  refine (aux hamiltonians norm_bound).trans_eq ?_
  rw [input_constraints.1]
  norm_num

/-- The same input at the lowest Suzuki level has a nonzero cubic
coefficient. Its off-diagonal entry distinguishes the two node outputs
in the single-subtraction circuit of Eqs. (3) and (53). -/
theorem base_cubic_data :
    generators.sum = 0 ∧ suzukiMass generators ≤ 12 ∧
    suzukiSeries (recursiveSuzukiGenerators generators 0) 3 =
      (Complex.I / 6) • !![(16 : ℂ), -8; -8, -16] := by
  refine ⟨cancellation, mass_bound, ?_⟩
  have hj : jet palindrome 3 = (16, -8, -8, -16) := by decide +kernel
  have hp : (-Complex.I)^3 = Complex.I := by
    rw [pow_succ, neg_sq, Complex.I_sq, neg_one_mul, neg_neg]
  change suzukiSeries base 3 = _
  rw [shape, corresponds, hj, prefactor, hp]
  norm_num [Nat.factorial, matrix]

/-- With identical Hamiltonians, node counts, time and recursion level, the
shifted combination meets the bound in Eq. (39) while the original one violates it
at every sufficiently small positive time. Only the coefficients differ. -/
theorem small_time_comparison (h : 4 ≤ N) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r →
      4 * t ≤ 3 * Real.log 2 / 40 ∧
      ‖shiftedSuzuki generators 1 2 N t - NormedSpace.exp (t • generators.sum)‖ ≤
        (40 * t) ^ 9 ∧ (40 * t) ^ 9 < ‖originalError N t‖ := by
  obtain ⟨r, hr, hf⟩ := no_ninth_order_on_right h (40 ^ 9) (by norm_num)
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨min r (3 * Real.log 2 / 160), by positivity, ?_⟩
  intro t ht htr
  obtain ⟨hu, hv⟩ := le_min_iff.mp htr
  have hs : ((1 : ℝ) + 1) * ((5 / 3 : ℝ) ^ 1 * 12 * t) ≤ Real.log 2 := by
    linarith only [hv, hp]
  refine ⟨by linarith only [hv], ?_, ?_⟩
  · have hc := shiftedSuzuki_bound generators 1 N (by omega) 12 t mass_bound ht.le (by simpa using hs)
      (weight_cap h)
    norm_num at hc
    exact hc
  · rw [mul_pow]
    exact hf t ht hu

end Qatlib.Papers.HamLCUSim12.SeventhOrder
