/-
Copyright (c) 2026 Qatlib Contributors (adaptation).
Qatlib adaptation released under Apache 2.0; original MIT notice retained below.
Authors: Lluis Eriksson, Qatlib Contributors
-/

/-
MIT License

Copyright (c) 2026 Lluis Eriksson

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Init

/-!
# Scalar lemmas from the NPT bound-entanglement certificate

These 18 integer and natural-number lemmas reproduce the MIT-licensed Lean source at
lluiseriksson/npt-bound-entanglement-certificates@021b34374d7ec6babae9c5d8836a35d3e2f519d2.
The file provides coefficient identities, scalar power inequalities, and
bounds used in connection with Faisal's [preprint](https://arxiv.org/abs/2611.34921v1).
The complex matrix and LOCC statements are a separate reconstruction task.
-/

@[expose] public section

namespace Qatlib.Papers.ErikssonNPT26

private theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  by_cases h : 0 <= x
  · exact Int.mul_nonneg h h
  · have hneg : 0 <= -x := by omega
    have hm := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hm
    exact hm

-- Theorem 1: Lemma 1 — Werner state rho = (23 I - 3 SWAP) / 1448 on C^8 x C^8
-- Trace = 23*64 - 3*8 = 1448, eigenvalues 23-3 = 20 > 0 and 23+3 = 26 > 0,
-- partial transpose eigenvalue on |u> is 23 - 3*8 = -1 < 0 (NPT).
/-- The trace numerator, positive eigenvalue numerators, and negative partial-transpose numerator
for the dimension-eight Werner coefficients. -/
theorem lemma1_werner_trace_and_spectrum :
    23 * 64 - 3 * 8 = 1448 /\
    0 < 23 - 3 /\
    0 < 23 + 3 /\
    (23 : Int) - 3 * 8 = -1 := by
  exact ⟨rfl, by omega, by omega, rfl⟩

-- Theorem 2: Lemma 2 — Local maps L(X) = 5 Tr(X) I - 3 X^T and M(X) = 18 Tr(X) I + 37 X
-- have strictly positive Choi spectra: spec(J_L) = {2, 8}, spec(J_M) = {18, 314}.
/-- The integer eigenvalues used for the two local Choi-spectrum checks. -/
theorem lemma2_local_choi_spectra :
    (5 : Int) - 3 = 2 /\
    (5 : Int) + 3 = 8 /\
    (18 : Int) > 0 /\
    (18 : Int) + 37 * 8 = 314 := by
  exact ⟨rfl, rfl, by omega, rfl⟩

-- Theorem 3: Lemma 2 — C(|u><u|) = (L \otimes M)(|u><u|) = 37 (23 I - 3 SWAP) = 37 * 1448 * rho
-- From 90*8 + 185 - 54 = 851 = 37*23 and 3*37 = 111.
/-- The coefficient and normalization identities for the local-map construction. -/
theorem lemma2_map_c_on_u_identity :
    90 * 8 + 185 - 54 = 37 * 23 /\
    3 * 37 = 111 /\
    37 * (23 * 64 - 3 * 8) = 37 * 1448 := by
  exact ⟨rfl, rfl, rfl⟩

-- Theorem 4: Appendix A Table I — Symmetry block decomposition of (C^8)^{otimes 4}
-- 56*1 + 336*3 + 280*6 + 8*22 + 28*42 = 4096 = 8^4.
/-- The five symmetry sectors contain 4,096 coordinates in total. -/
theorem appendix_a_block_partition_4096 :
    56 * 1 + 336 * 3 + 280 * 6 + 8 * 22 + 28 * 42 = 4096 /\
    8 * 8 * 8 * 8 = 4096 := by
  exact ⟨rfl, rfl⟩

-- Theorem 5: Exact full-space rank and kernel accounting for J - Q on (C^8)^{otimes 4}
-- Rank(J - Q) = 56*1 + 336*3 + 280*6 + 8*21 + 28*40 = 4032,
-- Nullity(J - Q) = 8*1 + 28*2 = 64 = dim(im(|u> \otimes I)).
/-- The sector counts for the 64-dimensional kernel and its 4,032-dimensional complement. -/
theorem appendix_a_jminusq_exact_kernel_64 :
    56 * 1 + 336 * 3 + 280 * 6 + 8 * 21 + 28 * 40 = 4032 /\
    8 * 1 + 28 * 2 = 64 /\
    4032 + 64 = 4096 := by
  exact ⟨rfl, rfl, rfl⟩

-- Theorem 6: Appendix A — Exact integer invariant of the 24 permutation coefficients m_pi
-- Sum of all 24 coefficients = 935; |S_4| = 24.
/-- The sum of the 24 permutation coefficients and the order of the four-letter permutation group. -/
theorem appendix_a_m_pi_invariants :
    (88 : Int) + 77 + 16 + 24 + 24 + 16 + 380 + 40
    + (-288) + 128 + (-525) + 760 + (-288) + (-525)
    + 884 + (-876) + 612 + (-756) + 128 + 760
    + (-876) + 2060 + (-756) + (-172) = 935 /\
    (24 : Nat) = 1 * 2 * 3 * 4 := by
  exact ⟨rfl, rfl⟩

-- Theorem 7: Lemma 4(iii) — Inductive tensor-power positivity:
-- If J = P + M and Q = P - M with P >= 0, M >= 0, then for every n >= 1,
-- J^n - Q^n >= 0 and J^n + Q^n >= 0 simultaneously!
/-- For nonnegative integer inputs, both the sum and difference of the displayed powers are
nonnegative at every natural exponent. -/
theorem lemma4_tensor_power_nonneg (P M : Int) (hP : 0 <= P) (hM : 0 <= M) :
    forall n : Nat,
      0 <= (P + M) ^ n - (P - M) ^ n /\
      0 <= (P + M) ^ n + (P - M) ^ n := by
  intro n
  induction n with
  | zero =>
      simp only [Int.pow_zero]
      exact ⟨by omega, by omega⟩
  | succ k ih =>
      have hSub := ih.1
      have hAdd := ih.2
      have h1 : (P + M) ^ (k + 1) - (P - M) ^ (k + 1)
          = P * ((P + M) ^ k - (P - M) ^ k) + M * ((P + M) ^ k + (P - M) ^ k) := by
        rw [Int.pow_succ, Int.pow_succ]
        rw [Int.mul_add, Int.mul_sub]
        rw [Int.mul_sub, Int.mul_add]
        rw [Int.mul_comm ((P + M) ^ k) P, Int.mul_comm ((P + M) ^ k) M,
            Int.mul_comm ((P - M) ^ k) P, Int.mul_comm ((P - M) ^ k) M]
        omega
      have h2 : (P + M) ^ (k + 1) + (P - M) ^ (k + 1)
          = P * ((P + M) ^ k + (P - M) ^ k) + M * ((P + M) ^ k - (P - M) ^ k) := by
        rw [Int.pow_succ, Int.pow_succ]
        rw [Int.mul_add, Int.mul_sub]
        rw [Int.mul_add, Int.mul_sub]
        rw [Int.mul_comm ((P + M) ^ k) P, Int.mul_comm ((P + M) ^ k) M,
            Int.mul_comm ((P - M) ^ k) P, Int.mul_comm ((P - M) ^ k) M]
        omega
      have t1 : 0 <= P * ((P + M) ^ k - (P - M) ^ k) := Int.mul_nonneg hP hSub
      have t2 : 0 <= M * ((P + M) ^ k + (P - M) ^ k) := Int.mul_nonneg hM hAdd
      have t3 : 0 <= P * ((P + M) ^ k + (P - M) ^ k) := Int.mul_nonneg hP hAdd
      have t4 : 0 <= M * ((P + M) ^ k - (P - M) ^ k) := Int.mul_nonneg hM hSub
      exact ⟨by rw [h1]; omega, by rw [h2]; omega⟩

-- Theorem 8: Lemma 4 — Exact 2x2 congruence E * [[A, B], [C, D]] * E^T for E = [[1, -1], [0, 1]]
-- Transforms [[C(|u><u|), C(|v><u|)], [C(|u><v|), C(|v><v|)]] into Omega_{v,w} with w = u - v.
/-- The scalar entries of the two-by-two congruence after subtracting the second coordinate from the
first. -/
theorem lemma4_congruence_block_transform (u v : Int) :
    (u * u - v * u - u * v + v * v) = (u - v) * (u - v) /\
    (v * u - v * v) = v * (u - v) /\
    (u * v - v * v) = (u - v) * v := by
  have h1 : (u - v) * (u - v) = u * u - v * u - u * v + v * v := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h2 : v * (u - v) = v * u - v * v := Int.mul_sub v u v
  have h3 : (u - v) * v = u * v - v * v := Int.sub_mul u v v
  exact ⟨h1.symm, h2.symm, h3.symm⟩

-- Theorem 9: Section 4 Remark — C_n is NOT completely copositive for any n >= 1
-- Eigenvalues of J_{L o T} are {5, -19} and of J_{M o T} are {55, -19},
-- so (-19) * 55 * (5 * 55)^k < 0 for every k >= 0.
/-- The two negative spectral coefficients and a negative integer product for every natural
exponent. -/
theorem sec4_not_completely_copositive :
    (5 : Int) - 3 * 8 = -19 /\
    (18 : Int) + 37 = 55 /\
    (18 : Int) - 37 = -19 /\
    forall k : Nat, (-19 : Int) * 55 * ((5 * 55) ^ k) < 0 := by
  have hPow : forall k : Nat, (0 : Int) < (5 * 55) ^ k := by
    intro k
    induction k with
    | zero => exact by omega
    | succ m ih =>
        rw [Int.pow_succ]
        have hpos : (0 : Int) < 5 * 55 := by omega
        exact Int.mul_pos ih hpos
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro k
  have hp := hPow k
  have hneg : (-19 : Int) * 55 = -1045 := rfl
  rw [hneg]
  omega

-- Theorem 10: Lemma 5 Step 4 — Population domination inequalities
-- From p_ij = a_ij + b_ij, a_ij >= 0, b_ij >= 0, a_0j >= a_1j, b_0j <= b_1j:
-- a_00 * a_11 <= p_00 * p_01, b_00 * b_11 <= p_10 * p_11, b_00 * a_11 <= p_01 * p_10.
/-- The three population-product bounds under the row inequalities on the natural-number inputs. -/
theorem lemma5_step4_population_domination
    (a00 a01 a10 a11 b00 b01 b10 b11 : Nat)
    (ha0 : a10 <= a00) (ha1 : a11 <= a01)
    (hb0 : b00 <= b10) (hb1 : b01 <= b11) :
    a00 * a11 <= (a00 + b00) * (a01 + b01) /\
    b00 * b11 <= (a10 + b10) * (a11 + b11) /\
    b00 * a11 <= (a01 + b01) * (a10 + b10) := by
  have _ := ha0
  have _ := hb1
  have h1 : a00 * a11 <= (a00 + b00) * (a01 + b01) :=
    Nat.mul_le_mul (Nat.le_add_right a00 b00) (Nat.le_trans ha1 (Nat.le_add_right a01 b01))
  have h2 : b00 * b11 <= (a10 + b10) * (a11 + b11) :=
    Nat.mul_le_mul (Nat.le_trans hb0 (Nat.le_add_left b10 a10)) (Nat.le_add_left b11 a11)
  have h3 : b00 * a11 <= (a10 + b10) * (a01 + b01) :=
    Nat.mul_le_mul (Nat.le_trans hb0 (Nat.le_add_left b10 a10)) (Nat.le_trans ha1 (Nat.le_add_right a01 b01))
  rw [Nat.mul_comm (a10 + b10) (a01 + b01)] at h3
  exact ⟨h1, h2, h3⟩

-- Theorem 11: Lemma 5 Step 5 — Rescaling invariance under X0 -> lambda X0, X1 -> X1 / lambda
-- Cleared identity: (lam * p00) * (lam * p01) * p10 * p11 = lam^2 * (p00 * p01 * p10 * p11)
-- and (lam * p01) * p10 = lam * (p01 * p10).
/-- Exact rescaling of the four-entry product and the cross product under a common integer factor. -/
theorem lemma5_step5_rescaling_invariance (lam p00 p01 p10 p11 : Int) :
    (lam * p00) * (lam * p01) * (p10 * p11) = (lam * lam) * (p00 * p01 * p10 * p11) /\
    (lam * p01) * p10 = lam * (p01 * p10) := by
  have h1 : (lam * p00) * (lam * p01) = (lam * lam) * (p00 * p01) := by
    rw [Int.mul_assoc lam p00 (lam * p01), <- Int.mul_assoc p00 lam p01,
        Int.mul_comm p00 lam, Int.mul_assoc lam p00 p01, <- Int.mul_assoc lam lam (p00 * p01)]
  have h2 : (lam * lam) * (p00 * p01) * (p10 * p11) = (lam * lam) * (p00 * p01 * p10 * p11) := by
    rw [Int.mul_assoc (lam * lam) (p00 * p01) (p10 * p11),
        Int.mul_assoc (p00 * p01) p10 p11]
  have h3 : (lam * p01) * p10 = lam * (p01 * p10) := Int.mul_assoc lam p01 p10
  exact ⟨by rw [h1, h2], h3⟩

-- Theorem 12: Lemma 5 Step 5 (h > g branch) —
-- If K^2 * h <= g^2 * h and g^4 = p00 * p11 * h^2 with h > g > 0 and K^2 <= p00 * p11, then K < g.
/-- A positive fourth-power identity and the bound on the square of K force K below g when h exceeds
g. -/
theorem lemma5_step5_h_gt_g_branch (K g h p00 p11 : Nat)
    (hg : 0 < g) (hgt : g < h)
    (hDef : g * g * g * g = p00 * p11 * (h * h))
    (hFirst : K * K <= p00 * p11) :
    K < g := by
  have h1 : K * K * (h * h) <= p00 * p11 * (h * h) :=
    Nat.mul_le_mul_right (h * h) hFirst
  rw [<- hDef] at h1
  have h2 : g * g < h * h := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
  by_cases hKg : K < g
  · exact hKg
  · have hge : g <= K := by omega
    have hK2 : g * g <= K * K := Nat.mul_le_mul hge hge
    have hposK : 0 < K * K := Nat.lt_of_lt_of_le (Nat.mul_pos hg hg) hK2
    have hstrict : g * g * (g * g) < K * K * (h * h) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (g * g) hK2) (Nat.mul_lt_mul_of_pos_left h2 hposK)
    have hassoc : g * g * g * g = g * g * (g * g) := by
      rw [Nat.mul_assoc (g * g) g g]
    rw [hassoc] at h1
    omega

-- Theorem 13: Lemma 5 Step 5 (Bernoulli amplification for tensor powers) —
-- For every a >= 0 and t >= 0, (a + 1)^t >= 1 + t * a (and in particular if K > g > 0,
-- K^t / g^t grows linearly without bound so K^t <= 4 * g^t for all t forces K <= g).
/-- The natural-number Bernoulli bound at every natural exponent. -/
theorem lemma5_step5_bernoulli_amplification (a : Nat) :
    forall t : Nat, 1 + t * a <= (a + 1) ^ t := by
  intro t
  induction t with
  | zero =>
      simp only [Nat.pow_zero, Nat.zero_mul]
      omega
  | succ k ih =>
      rw [Nat.pow_succ]
      have h1 : (1 + k * a) * (a + 1) <= (a + 1) ^ k * (a + 1) :=
        Nat.mul_le_mul_right (a + 1) ih
      have h2 : (1 + k * a) * (a + 1) = 1 + (k + 1) * a + k * a * a := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul]
        omega
      omega

-- Theorem 14: Lemma 6 — AM-GM coherence bound:
-- 4*p00*p11 <= (p00+p11)^2 and 4*p01*p10 <= (p01+p10)^2 => 16*p00*p01*p10*p11 <= s^2 * r^2
-- (i.e. (p00*p01*p10*p11)^{1/4} <= (1/2) * sqrt(s * r)).
/-- The coherence product bound obtained from the supplied integer population inequalities. -/
theorem lemma6_am_gm_coherence_bound (p00 p01 p10 p11 : Int)
    (h00 : 0 <= p00) (h01 : 0 <= p01) (h10 : 0 <= p10) (h11 : 0 <= p11) :
    16 * (p00 * p11) * (p01 * p10)
      <= ((p00 + p11) * (p00 + p11)) * ((p01 + p10) * (p01 + p10)) := by
  have am1 : 4 * (p00 * p11) <= (p00 + p11) * (p00 + p11) := by
    have hsq := int_sq_nonneg (p00 - p11)
    have hexp1 : (p00 - p11) * (p00 - p11) = p00 * p00 - 2 * (p00 * p11) + p11 * p11 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm p11 p00]
      omega
    have hexp2 : (p00 + p11) * (p00 + p11) = p00 * p00 + 2 * (p00 * p11) + p11 * p11 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm p11 p00]
      omega
    omega
  have am2 : 4 * (p01 * p10) <= (p01 + p10) * (p01 + p10) := by
    have hsq := int_sq_nonneg (p01 - p10)
    have hexp1 : (p01 - p10) * (p01 - p10) = p01 * p01 - 2 * (p01 * p10) + p10 * p10 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm p10 p01]
      omega
    have hexp2 : (p01 + p10) * (p01 + p10) = p01 * p01 + 2 * (p01 * p10) + p10 * p10 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm p10 p01]
      omega
    omega
  have hnn1 : 0 <= 4 * (p00 * p11) := Int.mul_nonneg (by omega) (Int.mul_nonneg h00 h11)
  have hnn2 : 0 <= 4 * (p01 * p10) := Int.mul_nonneg (by omega) (Int.mul_nonneg h01 h10)
  have hmul := Int.mul_le_mul am1 am2 hnn2 (Int.le_trans hnn1 am1)
  have h16 : (4 * (p00 * p11)) * (4 * (p01 * p10)) = 16 * (p00 * p11) * (p01 * p10) := by
    rw [Int.mul_assoc 4 (p00 * p11) (4 * (p01 * p10)),
        <- Int.mul_assoc (p00 * p11) 4 (p01 * p10),
        Int.mul_comm (p00 * p11) 4,
        Int.mul_assoc 4 (p00 * p11) (p01 * p10),
        <- Int.mul_assoc 4 4 ((p00 * p11) * (p01 * p10)),
        Int.mul_assoc 16 (p00 * p11) (p01 * p10)]
    rfl
  rw [h16] at hmul
  exact hmul

-- Theorem 15: Lemma 6 — Cauchy-Schwarz for Kraus-operator sums:
-- 4 * (s1 * r1) * (s2 * r2) <= (s1 * r2 + s2 * r1)^2, proving sqrt(s1*r1) + sqrt(s2*r2) <= sqrt((s1+s2)*(r1+r2)).
/-- The two-term integer cross-product inequality used in the coherence estimate. -/
theorem lemma6_cauchy_schwarz_kraus_sum (s1 r1 s2 r2 : Int) :
    4 * (s1 * r1) * (s2 * r2) <= (s1 * r2 + s2 * r1) * (s1 * r2 + s2 * r1) := by
  have hsq := int_sq_nonneg (s1 * r2 - s2 * r1)
  have hcross : (s1 * r2) * (s2 * r1) = (s1 * r1) * (s2 * r2) := by
    rw [Int.mul_assoc s1 r2 (s2 * r1), <- Int.mul_assoc r2 s2 r1,
        Int.mul_comm r2 s2, Int.mul_assoc s2 r2 r1, Int.mul_comm r2 r1,
        <- Int.mul_assoc s2 r1 r2, Int.mul_comm s2 r1, Int.mul_assoc r1 s2 r2,
        <- Int.mul_assoc s1 r1 (s2 * r2)]
  have hexp1 : (s1 * r2 - s2 * r1) * (s1 * r2 - s2 * r1)
      = (s1 * r2) * (s1 * r2) - 2 * ((s1 * r1) * (s2 * r2)) + (s2 * r1) * (s2 * r1) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (s2 * r1) (s1 * r2), hcross]
    omega
  have hexp2 : (s1 * r2 + s2 * r1) * (s1 * r2 + s2 * r1)
      = (s1 * r2) * (s1 * r2) + 2 * ((s1 * r1) * (s2 * r2)) + (s2 * r1) * (s2 * r1) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (s2 * r1) (s1 * r2), hcross]
    omega
  rw [Int.mul_assoc 4 (s1 * r1) (s2 * r2)]
  omega

-- Theorem 16: Lemma 6 — Exact radical-free algebraic proof of the Bell fidelity ceiling (1 + sqrt(2)) / 4:
-- For 0 <= s <= N and u >= 0 with u^2 <= s * (N - s) (representing u <= sqrt(s*(N-s))),
-- let 2*F = s + u; then (4*F - N)^2 = (2*s - N + 2*u)^2 <= 2 * N^2!
private theorem sq_sum_le_twice (a b : Int) :
    (a + b) * (a + b) <= 2 * (a * a + b * b) := by
  have hsq := int_sq_nonneg (a - b)
  have he1 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    omega
  have he2 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    omega
  omega

/-- The cleared-square fidelity inequality under the integer bound on the coherence square. -/
theorem lemma6_bell_fidelity_exact_algebraic_bound (s N u : Int)
    (hU : u * u <= s * (N - s)) :
    (2 * s - N + 2 * u) * (2 * s - N + 2 * u) <= 2 * (N * N) := by
  have hId : (2 * s - N) * (2 * s - N) + 4 * (s * (N - s)) = N * N := by
    have h1 : (2 * s - N) * (2 * s - N) = 4 * (s * s) - 4 * (s * N) + N * N := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm N (2 * s)]
      have hm : (2 * s) * (2 * s) = 4 * (s * s) := by
        rw [Int.mul_assoc 2 s (2 * s), <- Int.mul_assoc s 2 s, Int.mul_comm s 2,
            Int.mul_assoc 2 s s, <- Int.mul_assoc 2 2 (s * s)]
        rfl
      have hm2 : (2 * s) * N = 2 * (s * N) := Int.mul_assoc 2 s N
      rw [hm, hm2]
      omega
    have h2 : 4 * (s * (N - s)) = 4 * (s * N) - 4 * (s * s) := by
      rw [Int.mul_sub, Int.mul_sub]
    rw [h1, h2]
    omega
  have h4u : (2 * u) * (2 * u) = 4 * (u * u) := by
    rw [Int.mul_assoc 2 u (2 * u), <- Int.mul_assoc u 2 u, Int.mul_comm u 2,
        Int.mul_assoc 2 u u, <- Int.mul_assoc 2 2 (u * u)]
    rfl
  have hcs := sq_sum_le_twice (2 * s - N) (2 * u)
  rw [h4u] at hcs
  omega

-- Theorem 17: Theorem 1 — Exact rational bracket for (1 + sqrt(2))/4 < 0.61:
-- 6035/10000 < (1 + sqrt(2))/4 < 6036/10000 < 61/100 (verified via cleared squares).
/-- The three cleared-square comparisons for the rational bracket on the fidelity bound. -/
theorem lemma6_fidelity_strictly_below_061 :
    (4 * 6035 - 10000) * (4 * 6035 - 10000) < 2 * (10000 * 10000) /\
    2 * (10000 * 10000) < (4 * 6036 - 10000) * (4 * 6036 - 10000) /\
    2 * (100 * 100) < (4 * 61 - 100) * (4 * 61 - 100) := by
  exact ⟨by omega, by omega, by omega⟩

-- Theorem 18: Corollary 2 — Superactivation implies failure of both additivity and convexity:
-- If E_D(rho) = 0, E_D(sigma) = 0, E_D(rho x sigma) > 0, and E_D((rho' + sigma')/2) > 0,
-- then additivity (E(rho x sigma) = E(rho) + E(sigma)) and convexity (2*E(mix) <= E(rho') + E(sigma')) both fail.
/-- Zero individual values and positive product and mixture values imply the displayed two numerical
failures. -/
theorem corollary2_superactivation_nonconvexity (eRho eSig eProd eMix : Nat)
    (hRho : eRho = 0) (hSig : eSig = 0) (hProd : 0 < eProd) (hMix : 0 < eMix) :
    eProd != eRho + eSig /\ eRho + eSig < 2 * eMix := by
  have h1 : eProd != eRho + eSig := by
    have hne : eProd ≠ eRho + eSig := by omega
    exact bne_iff_ne.mpr hne
  exact ⟨h1, by omega⟩

end Qatlib.Papers.ErikssonNPT26
