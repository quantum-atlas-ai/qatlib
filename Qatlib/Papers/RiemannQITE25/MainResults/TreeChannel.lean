/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RiemannQITE25.MainResults.FlagTree
public import Qatlib.Papers.RiemannQITE25.MainResults.FlagChannel

@[expose] public section

/-!
# Exact channel recovery on all stored flags

The desired all-match phase is paid once at the root. The input of
the recovery instrument has all conjunction flags, the original data
and an arbitrary phase on each address. At output, all work bits are
reset to zero or read out with a local bra in the resolved history.
The history need not have a fixed probability by assumption.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RiemannQITE25.MainResults.TreeChannel

open Matrix WireSeparation FlagTree
open Qatlib.Foundations.MatrixAlgebra.ProjectiveFix Qatlib.Foundations.PureStateMath

variable {W : Type} [DecidableEq W] {T : FlagTree.Tree W}

/-- The final control bit of the reduction. -/
def root : FlagTree.Tree W → W
  | .leaf w => w
  | .join w _ _ => w

/-- A fully stored register sets its root iff all controls agree. -/
theorem root_match (hv : Valid T) (x : Address T) :
    stored T x (root T) = decide (x.val = leaves T) := by
  have hx : x.val ⊆ leaves T := Finset.mem_powerset.mp x.property
  have h : root T ∈ code T x.val ↔ leaves T ⊆ x.val := by
    cases T with
    | leaf w =>
      by_cases ha : w ∈ x.val <;> simp [root,code,leaves,ha]
    | join w l r =>
      obtain ⟨_,_,_,hw,hw'⟩ := hv
      have hl : w ∉ code l x.val := fun h => hw (code_subset l _ h)
      have hr : w ∉ code r x.val := fun h => hw' (code_subset r _ h)
      by_cases hu : leaves l ∪ leaves r ⊆ x.val <;> simp [root,code,leaves,hu,hl,hr]
  have he : leaves T ⊆ x.val ↔ x.val = leaves T :=
    ⟨fun h' => Finset.Subset.antisymm hx h',fun h' => by rw [h']⟩
  simp only [stored,h,he]

variable [Fintype W]

/-- One column for each logical input, with a phase supplied by the writer. -/
def encode (T : FlagTree.Tree W) (d : Address T → ℂ) : Matrix (Bits W) (Address T) ℂ :=
  Matrix.of fun y x => if y = stored T x then d x else 0

/-- The retained data row for each completely resolved history. -/
def readout (T : FlagTree.Tree W) (M : Map W) : Matrix (Address T) (Bits W) ℂ :=
  Matrix.of fun y x => M (clean T y) x

/-- Logical phase on the address where every bit is matched. -/
def logical (T : FlagTree.Tree W) (r : ℝ) : Matrix (Address T) (Address T) ℂ :=
  diagonal fun x => if x.val = leaves T then Complex.exp ((r : ℂ) * Complex.I) else 1

/-- Phase gate on the root wire in the physical register. -/
def pulse (T : FlagTree.Tree W) (r : ℝ) : Map W :=
  diagonal fun y => Rz r (y (root T)) (y (root T))

omit [Fintype W] in
/-- The desired diagonal phase is unitary. -/
theorem unitary (T : FlagTree.Tree W) (r : ℝ) :
    logical T r ∈ Matrix.unitaryGroup (Address T) ℂ := by
  apply diagonal_mem_unitaryGroup
  intro x
  split <;> simp


/-- Decode a single matrix entry without summing over irrelevant basis states. -/
theorem column (T : FlagTree.Tree W) (d : Address T → ℂ) (M : Map W) (x y : Address T) :
    (readout T M * encode T d) y x = M (clean T y) (stored T x) * d x := by
  simp [Matrix.mul_apply,encode,readout]

/-- The actual root rotation implements the all-match phase on the code. -/
theorem transfer (hv : Valid T) (d : Address T → ℂ) (r : ℝ) :
    pulse T r * encode T d = encode T d * logical T r := by
  ext y x
  rw [pulse,logical,diagonal_mul,mul_diagonal]
  by_cases hy : y = stored T x
  · simp [encode,hy,Rz,root_match hv,mul_comm]
  · simp [encode,hy]

variable {J : Type} [Fintype J] {K : J → Map W} {d : Address T → ℂ}

/-- The full physical instrument must preserve probability even off the code. -/
def Complete (T : FlagTree.Tree W) (K : J → Map W) : Prop :=
  ∑ j, (readout T (K j))ᴴ * readout T (K j) = 1

/-- Nonselective correctness on all data after the writer, with the
specified single phase before the measurement and feedback operations. -/
def Correct (T : FlagTree.Tree W) (d : Address T → ℂ) (K : J → Map W) (r : ℝ) : Prop :=
  ∀ ρ, kraus (fun j => readout T (K j) * (pulse T r * encode T d)) ρ =
    logical T r * ρ * (logical T r)ᴴ

/-- Correctness for one fixed angle implies the erasure identity. -/
theorem erases {r : ℝ} (hv : Valid T) (hc : Correct T d K r) :
    ∀ ρ, kraus (fun j => readout T (K j) * encode T d) ρ = ρ := by
  intro ρ
  let U := logical T r
  have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (unitary T r)
  have hi : U * (Uᴴ * ρ * U) * Uᴴ = ρ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
  have h := hc (Uᴴ * ρ * U)
  rw [show logical T r = U from rfl,hi] at h
  have he (X : Matrix (Address T) (Address T) ℂ) :
      kraus (fun j => readout T (K j) * (pulse T r * encode T d)) X =
        kraus (fun j => readout T (K j) * encode T d) (U * X * Uᴴ) := by
    simp only [transfer hv,kraus,conjTranspose_mul,Matrix.mul_assoc,U]
  rwa [he,hi] at h

/-- The all-match address used to evaluate the common branch amplitude. -/
def allMatched (T : FlagTree.Tree W) : Address T :=
  ⟨leaves T,Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩

/-- An amplitude of a recovered record, before the addressed phase. -/
def scalar (T : FlagTree.Tree W) (d : Address T → ℂ) (M : Map W) : ℂ :=
  (readout T M * encode T d) (allMatched T) (allMatched T)

/-- Every diagonal entry on the stored inputs gives the same branch amplitude. -/
theorem entry {r : ℝ} (hv : Valid T) (hc : Correct T d K r) (j : J) (x : Address T) :
    K j (clean T x) (stored T x) * d x = scalar T d (K j) := by
  rw [← column,FlagChannel.scalar (erases hv hc) (allMatched T) j]
  simp [scalar]

/-- The squared amplitudes sum to one. -/
theorem normalized {r : ℝ} (hv : Valid T) (hc : Correct T d K r) :
    ∑ j, ‖scalar T d (K j)‖ ^ 2 = 1 :=
  FlagChannel.normalized (erases hv hc) (allMatched T)

end Qatlib.Papers.RiemannQITE25.MainResults.TreeChannel
