/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.FinalSupport.Axis
public import Qatlib.Papers.QImagTime19.MainResults.BackwardTest
import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.TangentFit
import Qatlib.Papers.QImagTime19.MainResults.LocalSolver.DomainInput

@[expose] public section

/-!
# Eliminate one nearly pure site from a local observation

For a Hermitian contraction on S, compress one wire to the chosen
direction. The new test lives on the remaining physical coordinates,
has norm at most one, and agrees with the old test between the two
one-wire projections.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FinalSupport

open Matrix LocalSupport LocalFilter LatticeSupport
open scoped Matrix.Norms.L2Operator

open LocalSolver BackwardTest

variable {N : ℕ} {S : Finset (Fin N)} {A : Matrix (Bits N) (Bits N) ℂ}
  {i : Fin N} {u : State Bool}

/-- Compression to the zero environment followed by identity extension. -/
private def restrictTo (S : Finset (Fin N)) (A : Matrix (Bits N) (Bits N) ℂ) :=
  lift (splitSites S) (localTerm S A)

private theorem entry (hA : Supported S A) {x y : Bits N} (hx : x i = false)
    (hy : y i = false) : restrictTo (S.erase i) A x y = A x y := by
  obtain ⟨M,rfl⟩ := hA
  let T := S.erase i
  let out (x : Bits N) (j : {l // l ∉ T}) := x j.val
  let inp (x : Bits N) (j : T) := x j.val
  let zero (x : Bits N) := (splitSites T).symm (fun _ => false, inp x)
  have hz (z : Bits N) : (splitSites T) (zero z) = (fun _ => false,inp z) :=
    Equiv.apply_symm_apply _ _
  have he : out x = out y ↔ (fun j : {l // l ∉ S} => x j.val) = fun j => y j.val := by
    constructor
    · intro h
      exact funext fun j => congrFun h ⟨j.val,fun h' => j.property (Finset.mem_of_mem_erase h')⟩
    · intro h
      funext j
      by_cases hj : j.val = i
      · exact (congrArg x hj).trans (hx.trans (hy.symm.trans (congrArg y hj).symm))
      · exact congrFun h ⟨j.val,fun h' => j.property (Finset.mem_erase.mpr ⟨hj,h'⟩)⟩
  have ho (z : Bits N) : (fun j : {l // l ∉ S} => zero z j.val) = fun _ => false := by
    funext j
    exact congrFun (congrArg Prod.fst (hz z)) ⟨j.val,fun h => j.property (Finset.mem_of_mem_erase h)⟩
  have hi (z : Bits N) (h : z i = false) :
      (fun j : S => zero z j.val) = fun j => z j.val := by
    funext j
    by_cases hj : j.val = i
    · rw [hj,h]
      exact congrFun (congrArg Prod.fst (hz z)) ⟨i,Finset.notMem_erase _ _⟩
    · exact congrFun (congrArg Prod.snd (hz z)) ⟨j.val, Finset.mem_erase.mpr ⟨hj,j.property⟩⟩
  change (if out x = out y then lift (splitSites S) M (zero x) (zero y) else 0) = _
  simp only [he,splitSites_apply,ho x,ho y,ite_true,hi x hx,hi y hy]

private theorem zero_compression (ha : Supported S A) :
    let P := Matrix.diagonal fun x : Bits N => if x i then (0:ℂ) else 1
    P * A * P = P * restrictTo (S.erase i) A * P := by
  intro P
  ext x y
  simp only [P, Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases hx : x i <;> cases hy : y i <;> simp
  exact (entry ha hx hy).symm

/-- A contraction on one fewer site with the same matrix elements
between states fixed in the selected qubit direction. -/
theorem compress (hi : i ∈ S) (hu : ‖u‖ = 1)
    (ha : Supported S A) (hh : A.IsHermitian) (hn : ‖A‖ ≤ 1) :
    let P := wire i (ray u)
    ∃ B, Supported (S.erase i) B ∧ B.IsHermitian ∧ ‖B‖ ≤ 1 ∧ P * A * P = P * B * P := by
  intro P
  let U := wire i (frame u)
  have hU : LocalUnitary (splitSites {i}) U := frame_local i hu
  have hg : U ∈ Matrix.unitaryGroup (Bits N) ℂ := by
    obtain ⟨V,hV,he⟩ := hU
    rw [he]
    exact lift_unitary _ hV
  let D := Uᴴ * A * U
  have hs : Supported S D := by
    have hs' : prior {i} S = S := by
      unfold prior
      split
      · rfl
      · exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hi)
    rw [← hs']
    exact BackwardTest.supported ha hU
  obtain ⟨hd,hb⟩ := contraction hh hn hg
  let T := S.erase i
  let B := restrictTo T D
  have hB : Supported T B := ⟨_,rfl⟩
  have hM : (localTerm T D).IsHermitian := hd.submatrix _
  refine ⟨B,hB,?_,?_,?_⟩
  · rw [Matrix.IsHermitian, show B = lift (splitSites T) (localTerm T D) from rfl,
      lift_adjoint, hM.eq]
  · exact (lift_norm _ _).trans ((block_norm (splitSites T) (fun _ => false) D).trans hb)
  · have he : Uᴴ * B * U = B := unchanged (by simp [T]) hB hU
    let Z := Matrix.diagonal fun x : Bits N => if x i then (0:ℂ) else 1
    have hz : Z * D * Z = Z * B * Z := zero_compression hs
    have hp : P = U * Z * Uᴴ := wire_ray i u
    rw [hp]
    calc
      _ = U * (Z * D * Z) * Uᴴ := by simp only [D, Matrix.mul_assoc]
      _ = U * (Z * (Uᴴ * B * U) * Z) * Uᴴ := by rw [he,hz]
      _ = _ := by simp only [Matrix.mul_assoc]

end Qatlib.Papers.QImagTime19.MainResults.FinalSupport
