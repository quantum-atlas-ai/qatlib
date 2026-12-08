/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.QWalkConnect06.MainResults
import Mathlib.Tactic

/-!
# Even-length execution of the one-dimensional walk

[Strauch2006], p. 2, Eqs. (6)–(9), takes an even number τ of discrete steps
by applying a two-step walk τ/2 times. Each source step performs a coin rotation
followed by a displacement conditioned on the coin. Here the word is in
chronological order and its execution uses the source's fixed-momentum matrices.
-/

@[expose] public section

namespace Qatlib.Papers.QWalkConnect06.MainResults

open Qatlib.Papers.QWalkConnect06.MainResults

/-- The two elementary physical operations in one step of Eq. (6). -/
inductive WalkOperation where
  | coin
  | displacement
  deriving DecidableEq

/-- Perform r copies of the chronological two-step block. -/
def pairedWord : ℕ → List WalkOperation
  | 0 => []
  | r+1 => .coin :: .displacement :: .coin :: .displacement :: pairedWord r

/-- The fixed-momentum matrix of an elementary operation. -/
noncomputable def WalkOperation.matrix (k θ : ℝ) : WalkOperation → M2
  | .coin => rotX θ
  | .displacement => diagZ k

/-- Execute the earliest listed operation first on the column state. -/
noncomputable def runWord (k θ : ℝ) : List WalkOperation → M2
  | [] => 1
  | op :: tail => runWord k θ tail * op.matrix k θ

/-- The actual chronological matrix word for r copies of the double step is U^(2r). -/
theorem paired_word_run (k θ : ℝ) (r : ℕ) : runWord k θ (pairedWord r) = Ustep k θ ^ (2*r) := by
  induction r with
  | zero => simp [pairedWord,runWord]
  | succ r ih =>
    rw [Nat.mul_succ, pow_add]
    simp only [pairedWord,runWord,WalkOperation.matrix,ih,Ustep,pow_two,Matrix.mul_assoc]

/-- Each physical operation appears 2r times, giving a total of 4r operations. -/
theorem paired_word_counts (r : ℕ) :
    (pairedWord r).count .coin = 2*r ∧ (pairedWord r).count .displacement = 2*r ∧
      (pairedWord r).length = 4*r := by
  induction r with
  | zero => simp [pairedWord]
  | succ r ih =>
    obtain ⟨hc,hd,hl⟩ := ih
    simp [pairedWord, hc,hd,hl, Nat.mul_succ, Nat.add_assoc]

/-- For the source angle π/2−δ, removing one global minus sign per pair leaves
r powers of the exact doubled-step matrix from Eq. (8). -/
theorem paired_word_phase (k δ : ℝ) (r : ℕ) :
    runWord k (Real.pi/2-δ) (pairedWord r) = ((-1 : ℂ)^r) • (dblLead k δ)^r := by
  rw [paired_word_run,pow_mul,pow_two,Ustep_sq_eq,smul_pow]

/-- For any even τ the word comprises τ/2 pairs and incurs τ rotations plus τ
conditional displacements. Its action is the τ-step walk on that momentum sector. -/
theorem even_walk_accounting (k θ : ℝ) (τ : ℕ) (hτ : Even τ) :
    runWord k θ (pairedWord (τ/2)) = Ustep k θ ^ τ ∧
      (pairedWord (τ/2)).count .coin = τ ∧
      (pairedWord (τ/2)).count .displacement = τ ∧
      (pairedWord (τ/2)).length = 2*τ := by
  obtain ⟨r,hr⟩ := hτ
  have ht : τ/2 = r := by omega
  have he : τ = 2*r := by omega
  rw [ht,he]
  obtain ⟨hc,hd,hl⟩ := paired_word_counts r
  exact ⟨paired_word_run _ _ _,hc,hd,by omega⟩

/-- The four types of native factors in the symmetric three-dimensional step. -/
inductive SpatialOperation where
  | halfX
  | halfY
  | fullZ
  | coin
  deriving DecidableEq

/-- Chronological order of the six physical rotations in Eq. (24). -/
def symmetricWord : List SpatialOperation := [.coin,.halfX,.halfY,.fullZ,.halfY,.halfX]

/-- The four-dimensional matrix of each displayed factor of Eq. (24). -/
noncomputable def SpatialOperation.matrix (kx ky kz θ : ℝ) : SpatialOperation → M4
  | .halfX => rotT4 kZX (kx/2)
  | .halfY => rotT4 kZY (ky/2)
  | .fullZ => rotT4 kZZ kz
  | .coin => rotT4 kXI θ

/-- Eq. (24) executes the symmetric six-factor word in the stated order. The two
half-rotations in each of x and y are counted separately. -/
theorem symmetric_word_accounting (kx ky kz θ : ℝ) :
    ((symmetricWord.map (SpatialOperation.matrix kx ky kz θ)).reverse.prod = U3 kx ky kz θ) ∧
      symmetricWord.count .halfX = 2 ∧ symmetricWord.count .halfY = 2 ∧
      symmetricWord.count .fullZ = 1 ∧ symmetricWord.count .coin = 1 := by
  constructor
  · simp [symmetricWord,SpatialOperation.matrix,U3,Matrix.mul_assoc]
  · decide

end Qatlib.Papers.QWalkConnect06.MainResults
