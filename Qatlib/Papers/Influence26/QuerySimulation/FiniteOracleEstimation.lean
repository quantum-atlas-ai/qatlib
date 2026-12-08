/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.Influence26.QuerySimulation.Acceptance
public import Qatlib.Papers.Influence26.QuerySimulation.OracleTails
import Mathlib.Tactic

/-!
# Acceptance estimation on a finite part of the infinite random oracle

[AaronsonAmbainis2014], Theorem 3.5. Encoding a finite oracle table as a cube point transports
the error of a concrete response tree exactly to its cylinder under the infinite product law.
Applied to the bounded-polynomial simulation this supplies the per-input probability estimate.
The statement chooses a tree for each polynomial and does not bound its construction time.
-/

@[expose] public section
namespace Qatlib.Papers.Influence26.OracleSimulation
open Qatlib.Papers.Influence26 (Cube card_cube uniformMean)
open MeasureTheory Filter
open Qatlib.Concepts.ProbabilityCore.DistributionAA (CubeDegreeLE)
open Qatlib.Papers.Influence26
open Qatlib.Papers.Influence26.UniformSimulation
open Qatlib.Papers.AADistrib26
open scoped ENNReal

/-- Relabeling a uniformly random finite table gives exactly the uniform risk of the
tree on its cube of input bits. -/
theorem oracle_failure_probability (s : Finset (List Bool)) (e : (s → Bool) ≃ Cube s.card)
    (f : Cube s.card → ℝ) (tree : ResponseTree s.card Bool) (ε : ℝ) :
    randomBitOracleLaw {ω | ε < |tree.eval (e (s.restrict ω)) - f (e (s.restrict ω))|} =
      ENNReal.ofReal (risk ε f tree) := by
  classical
  let B := Finset.univ.filter (fun x : Cube s.card => ε < |tree.eval x - f x|)
  have event : {ω : List Bool → Bool | ε < |tree.eval (e (s.restrict ω)) - f (e (s.restrict ω))|} =
      cylinder (α := fun _ : List Bool => Bool) s ((B.map e.symm.toEmbedding : Finset (s → Bool)) : Set (s → Bool)) := by
    ext ω
    simp [B, mem_cylinder]
  rw [event, finite_failure_cylinder, Finset.card_map]
  have fraction : risk ε f tree = (B.card : ℝ) / (2 : ℝ)^s.card := by
    simp [risk, uniformMean, loss, Finset.sum_boole, B]
  rw [fraction, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat 2]

/-- Coordinate relabeling of a restricted oracle table. Each coordinate reads one
specified address of the original oracle. -/
def tableCoordinates (s : Finset (List Bool)) (address : Fin s.card ≃ s) :
    (s → Bool) ≃ Cube s.card where
  toFun table j := table (address j)
  invFun bits a := bits (address.symm a)
  left_inv table := by funext a; simp
  right_inv bits := by funext j; simp

/-- Every finite bounded acceptance polynomial admits a tree with polynomially bounded
depth and at most δ failure probability over the single infinite random bit oracle. -/
theorem bounded_polynomial_oracle_estimation (s : Finset (List Bool)) (address : Fin s.card ≃ s)
    (d : ℕ) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (f : Cube s.card → ℝ)
    (hd : CubeDegreeLE d f) (hb : ∀ x, f x ∈ Set.Icc 0 1) :
    ∃ tree : ResponseTree s.card Bool, (tree.depth : ℝ) ≤ (2*(d:ℝ))^8 / (ε^14 * δ^8) ∧
      randomBitOracleLaw {ω | ε < |tree.eval (fun j => ω (address j)) - f (fun j => ω (address j))|} ≤
        ENNReal.ofReal δ := by
  obtain ⟨tree, depth, exception⟩ := bounded_cube_estimation d ε δ hε hδ f hd hb
  exact ⟨tree, depth, (oracle_failure_probability s (tableCoordinates s address) f tree ε).le.trans (ENNReal.ofReal_le_ofReal exception)⟩

/-- For a countable collection of input-indexed bounded acceptance polynomials there is
a family of trees with the displayed depths that succeeds on a 1−o(1) fraction of the
inputs of each length, almost surely on a single common oracle. The family is allowed to
be nonuniform in its machine and input indices. -/
theorem almost_sure_nonuniform_estimation
    (s : ℕ → (n : ℕ) → (Fin n → Bool) → Finset (List Bool))
    (address : ∀ m n x, Fin (s m n x).card ≃ s m n x)
    (d : ℕ → (n : ℕ) → (Fin n → Bool) → ℕ) (ε : ℝ) (hε : 0 < ε)
    (f : ∀ m n x, Cube (s m n x).card → ℝ)
    (hd : ∀ m n x, CubeDegreeLE (d m n x) (f m n x))
    (hb : ∀ m n x y, f m n x y ∈ Set.Icc 0 1) :
    ∃ t : ∀ m n x, ResponseTree (s m n x).card Bool,
      (∀ m n x, ((t m n x).depth : ℝ) ≤
        (2*(d m n x:ℝ))^8 / (ε^14 * (1 / ((n:ℝ)+1)^3)^8)) ∧
      ∀ᵐ ω ∂randomBitOracleLaw, ∀ m, ∀ᶠ n in Filter.atTop,
        oracleErrorFraction n (fun x => {v |
          let y := fun j => v (address m n x j)
          ε < |(t m n x).eval y - f m n x y|}) ω <
            ENNReal.ofReal (1 / ((n:ℝ)+1)) := by
  classical
  have existsTrees (m n : ℕ) (x : Fin n → Bool) :=
    bounded_polynomial_oracle_estimation (s m n x) (address m n x) (d m n x) ε
      (1 / ((n:ℝ)+1)^3) hε (by positivity) (f m n x) (hd m n x) (hb m n x)
  choose t depth exceptional using existsTrees
  refine ⟨t, depth, random_oracle_eventual_error_fractions _ ?_ exceptional⟩
  intro m n x
  exact MeasurableSet.cylinder (α := fun _ : List Bool => Bool) (s m n x) (Set.toFinite
    {z : s m n x → Bool | ε < |(t m n x).eval (fun j => z (address m n x j)) - f m n x (fun j => z (address m n x j))|}).measurableSet

end Qatlib.Papers.Influence26.OracleSimulation
