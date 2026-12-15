/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.UnitaryApprox.RotationGates.SignedRotations
public import Qatlib.Concepts.Circuit.Gates.GateTables.GrayUniversal.Section8GrayUniversalityElem

@[expose] public section

/-!
# Exact complex unitary synthesis by rotation words

A signed controlled Y rotation at angle π, dressed with three phase gates, implements CNOT
exactly. Euler decomposition supplies the single-qubit compilation with one scalar phase per
block. Combining these replacements with Gray-code synthesis gives a word on the original
nonempty Boolean register. All ordered pairs of distinct wires are assumed available for
controlled rotations. The exact construction consumes real angles and leaves one explicit
register-wide phase.

This realizes the complex gate family of [BartheEtAl2025], Lemma 2, using the elementary
decomposition from [BarencoEtAl1995], Section 8.
-/

set_option autoImplicit false

namespace Qatlib.Concepts.UnitaryApprox.RotationGates

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/-- The scalar phase determined by a real angle. -/
noncomputable def phase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

/-- Scalar phases compose by addition of their real angles. -/
theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp [phase, add_mul, Complex.exp_add]

/-- The scalar phase has modulus one. -/
theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

/-- Lifting a qubit matrix commutes with a scalar multiplier on the entire register. -/
theorem wire_gate_smul {n : ℕ} (w : Fin n) (z : ℂ) (U : Matrix Bool Bool ℂ) :
    wireGate n w (z • U) = z • wireGate n w U := by
  ext x y
  simp only [wireGate_apply, Matrix.smul_apply]
  split <;> simp

/-- The phase gate on a register is diagonal, with phase on the `true` bit. -/
theorem wire_rz_diagonal {n : ℕ} (w : Fin n) (θ : ℝ) :
    wireGate n w (Rz θ) = Matrix.diagonal (fun x : Reg n => if x w then phase θ else 1) := by
  ext x y
  rw [wireGate_apply, Matrix.diagonal_apply]
  by_cases h : ∀ k : Fin n, k ≠ w → x k = y k
  · rw [ite_eq_left h, Rz, Matrix.diagonal_apply]
    have he : x w = y w ↔ x = y := by
      refine ⟨fun hw => funext fun k => ?_, fun hxy => congrFun hxy w⟩
      by_cases hk : k = w
      · simpa [hk] using hw
      · exact h k hk
    rw [if_congr he rfl rfl]
    rfl
  · have hxy : x ≠ y := fun he => h (by simp [he])
    simp [h, hxy]

/-- Four native rotations implement CNOT with no residual phase. -/
noncomputable def cnotRotationWord {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    List (RotationGate n ℝ) :=
  [.rz t (-(Real.pi / 2)), .cry c t hct Real.pi, .rz t (Real.pi / 2), .rz c (-(Real.pi / 2))]

/-- The four-rotation word has the exact register matrix of controlled-NOT. -/
theorem cnot_rotation_word_exact {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    wordMatrix id (cnotRotationWord c t hct) = cnotGate n c t := by
  have hp : phase (Real.pi / 2) = Complex.I := by
    rw [phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  have hm : phase (-(Real.pi / 2)) = -Complex.I := by
    rw [phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  simp only [cnotRotationWord, wordMatrix, gateMatrix, id_eq, one_mul, wire_rz_diagonal, hp, hm]
  ext x y
  simp only [Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul,
    controlledRy, controlSelect,
    Matrix.of_apply, wireGate_apply, Matrix.one_apply, cnotGate, permMatrix]
  cases hc : x c with
  | false =>
    by_cases hxy : x = y
    · subst y
      by_cases ht : x t = true <;> simp [hc, ht, Complex.I_mul_I]
    · have hn : x ≠ Function.update y t (y t ^^ y c) := by
        intro he
        have hyc : y c = false := by simpa [Function.update_of_ne hct, hc] using (congrFun he c).symm
        exact hxy (by simpa [hyc, Function.update_eq_self] using he)
      simp [hxy, hn]
  | true =>
    by_cases hs : ∀ k : Fin n, k ≠ t → x k = y k
    · have hyc : y c = true := (hs c hct).symm.trans hc
      have he : x = Function.update y t (y t ^^ y c) ↔ x t = (y t ^^ y c) := by
        refine ⟨fun h => by simpa using congrFun h t, fun h => funext fun k => ?_⟩
        by_cases hk : k = t
        · simpa [hk] using h
        · simpa [Function.update_of_ne hk] using hs k hk
      have hentry (a b : Bool) :
          ((-Complex.I * (if a then Complex.I else 1)) * ry Real.pi a b) *
              (if b then -Complex.I else 1) = if a = (b ^^ true) then 1 else 0 := by
        cases a <;> cases b <;> simp [ry_apply, Complex.I_mul_I]
      have he' : x = Function.update y t (!y t) ↔ x t = !y t := by simpa [hyc] using he
      simpa only [ite_eq_left hs, hyc, he', Bool.xor_true, eq_self, ite_true] using hentry (x t) (y t)
    · have hn : x ≠ Function.update y t (y t ^^ y c) := by
        intro he
        exact hs (fun k hk => by simpa [Function.update_of_ne hk] using congrFun he k)
      simp [hs, hn]

/-- The determinant-one Z convention is a phase times the phase-gate convention. -/
theorem euler_phase_eq (a : ℝ) : qubitEulerPhase a = phase (a / 2) • Rz (-a) := by
  ext i j
  have hexp : phase (a / 2) * phase (-a) = phase (-(a / 2)) := by
    rw [← phase_add, show a / 2 + -a = -(a / 2) by ring]
  cases i <;> cases j
  · simp [qubitEulerPhase_ff, phase, Rz]
  · simp [qubitEulerPhase_ft, Rz]
  · simp [qubitEulerPhase_tf, Rz]
  · simpa [qubitEulerPhase_tt, phase, Rz] using hexp.symm

/-- The Euler word lists the rightmost Euler factor first to match chronological execution. -/
noncomputable def eulerRotationWord {n : ℕ} (w : Fin n) (p : KnownQubitAngles) :
    List (RotationGate n ℝ) := [.rz w (-p.beta), .ry w (-p.theta), .rz w (-p.alpha)]

/-- A lifted single-qubit Euler block is a three-rotation word times a register-wide phase. -/
theorem euler_rotation_word_exact {n : ℕ} (w : Fin n) (p : KnownQubitAngles) :
    wireGate n w (knownQubitUnitary p) =
      phase (p.delta + p.alpha / 2 + p.beta / 2) • wordMatrix id (eulerRotationWord w p) := by
  have hre : ry (-p.theta) = qubitEulerRotation p.theta := by simp [ry]
  have he : knownQubitUnitary p = phase (p.delta + p.alpha / 2 + p.beta / 2) •
      (Rz (-p.alpha) * qubitEulerRotation p.theta * Rz (-p.beta)) := by
    simp only [knownQubitUnitary, euler_phase_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      phase, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]
    congr 1
    ring
  rw [he, wire_gate_smul]
  simp only [eulerRotationWord, wordMatrix, gateMatrix, id_eq, one_mul, hre, ← wireGate_mul]

/-- Each legal local gate compiles to at most four rotations and a scalar phase. -/
theorem local_gate_rotation_word {n : ℕ} (g : ReflectionGate n) (hg : reflectionGateLegal g) :
    ∃ θ : ℝ, ∃ gs : List (RotationGate n ℝ),
      gs.length ≤ 4 ∧ reflectionGateMatrix g = phase θ • wordMatrix id gs := by
  rcases g with ⟨w, U⟩ | ⟨c, t⟩
  · let p := knownQubitAnglesOfUnitary U
    have hp : knownQubitUnitary p = U := (knownQubitEuler_explicit_angles_cover_unitaries U hg).1
    refine ⟨p.delta + p.alpha / 2 + p.beta / 2, eulerRotationWord w p,
      by simp [eulerRotationWord], ?_⟩
    exact hp ▸ euler_rotation_word_exact w p
  · change c ≠ t at hg
    refine ⟨0, cnotRotationWord c t hg, by simp [cnotRotationWord], ?_⟩
    change cnotGate n c t = phase 0 • wordMatrix id (cnotRotationWord c t hg)
    rw [cnot_rotation_word_exact]
    simp [phase]

/-- A legal local word compiles by replacing its constituent gates and adding their phases. -/
theorem local_word_rotations {n : ℕ} (gs : List (ReflectionGate n)) (hg : reflectionLegal gs) :
    ∃ θ : ℝ, ∃ hs : List (RotationGate n ℝ),
      hs.length ≤ 4 * gs.length ∧ reflectionProgramMatrix gs = phase θ • wordMatrix id hs := by
  induction gs with
  | nil => exact ⟨0, [], by simp, by simp [phase, reflectionProgramMatrix, wordMatrix]⟩
  | cons g gs ih =>
    obtain ⟨θ, g', hl, he⟩ := local_gate_rotation_word g (hg g (by simp))
    obtain ⟨φ, gs', hls, hes⟩ := ih (fun k hk => hg k (List.mem_cons_of_mem g hk))
    refine ⟨φ + θ, g' ++ gs', ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, Nat.mul_succ]
      omega
    · rw [reflectionProgramMatrix, he, hes, word_matrix_append, phase_add, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]

/-- Every complex unitary on a nonempty register has an exact native rotation word up to a
scalar phase, with a dimension-dependent length bound independent of the input unitary. -/
theorem unitary_rotation_word (n : ℕ) (hn : 1 ≤ n) (U : Matrix (Reg n) (Reg n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Reg n) ℂ) :
    ∃ θ : ℝ, ∃ gs : List (RotationGate n ℝ),
      gs.length ≤ 4 * (2 ^ (n - 1) * (2 ^ n + 1) * ((2 * n - 1) * (256 * n ^ 2 + 2 * n - 2))) ∧
      U = phase θ • wordMatrix id gs := by
  obtain ⟨hs, hlegal, hlength, _, _, hsem⟩ :=
    Qatlib.Concepts.GateTables.GrayUniversal.section8GrayUniversality n hn U hU
  have he : reflectionProgramMatrix hs = U := by
    ext x y
    have h := congrFun (hsem (Ket y)) x
    simpa [run_reflectionCompile, ApplyGate, Qatlib.Foundations.PureStateMath.Ket,
      Matrix.mulVec, dotProduct] using h
  obtain ⟨θ, gs, hg, hrot⟩ := local_word_rotations hs hlegal
  exact ⟨θ, gs, hg.trans (Nat.mul_le_mul_left 4 hlength), he ▸ hrot⟩

end Qatlib.Concepts.UnitaryApprox.RotationGates
