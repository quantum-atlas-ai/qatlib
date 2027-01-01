/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.LocalLists.Build
public import Qatlib.Papers.LindbladSim16.MainResults.SignLogic.Budget
public import Qatlib.Papers.LindbladSim16.MainResults.LocalBound.Corollary

@[expose] public section

/-!
# Local diagonal jumps on independent supports
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.LocalCases

open Matrix hiding gram
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Papers.LindbladSim16.MainResults.SignLogic (Supported data Computes)
open Qatlib.Papers.LindbladSim16.MainResults.LocalBound (site localTarget)
open Qatlib.Papers.LindbladSim16.MainResults.Euler (Spec)
open Qatlib.Papers.LindbladSim16.MainResults.LocalLists (Data)

variable {W : Type} [Fintype W] [DecidableEq W] {n m k w g : ℕ} {t : ℝ}

/-- The active wires are allowed to be different for every jump. -/
def Small (s : Fin m → SignCube W) (k : ℕ) :=
  ∀ j, ∃ S : Finset W, S.card ≤ k ∧ Supported S (s j)

private def factors (s : SignCube W) (j : Fin (Fintype.card W)) :=
  if s ((Fintype.equivFin W).symm j) then (1 : Matrix Bool Bool ℂ) else PauliZ

private theorem representation (s : SignCube W) :
    (GateBound.string s).submatrix (data W).symm (data W).symm =
      productMatrix (factors s) := by
  ext x y
  let u := (basis W).symm ((data W).symm x)
  let v := (basis W).symm ((data W).symm y)
  have he : (data W).symm x = basis W u := (Equiv.apply_symm_apply (basis W) _).symm
  have hf : (data W).symm y = basis W v := (Equiv.apply_symm_apply (basis W) _).symm
  rw [Matrix.submatrix_apply,he,hf,string_entries]
  unfold productMatrix
  rw [←(Fintype.equivFin W).prod_comp]
  have hx (a : W) : x (Fintype.equivFin W a) = decide (a ∈ u) := by
    have ht := congrFun ((data W).apply_symm_apply x) (Fintype.equivFin W a)
    refine ht.symm.trans ?_
    change decide ((Fintype.equivFin W).symm (Fintype.equivFin W a) ∈ u) = _
    simp
  have hy (a : W) : y (Fintype.equivFin W a) = decide (a ∈ v) := by
    have ht := congrFun ((data W).apply_symm_apply y) (Fintype.equivFin W a)
    refine ht.symm.trans ?_
    change decide ((Fintype.equivFin W).symm (Fintype.equivFin W a) ∈ v) = _
    simp
  simp only [factors,Equiv.symm_apply_apply,hx,hy]

theorem locality {s : SignCube W} {S : Finset W} (hs : Supported S s)
    (hk : S.card ≤ k) (z : ℂ) :
    LocalPauli.Supported (data W) k (z • GateBound.string s) := by
  let f := Fintype.equivFin W
  let T := S.map f.toEmbedding
  refine ⟨T,(Finset.card_map _).le.trans hk,?_⟩
  change TensorLocalOn T (z • ((GateBound.string s).submatrix (data W).symm (data W).symm))
  rw [representation]
  refine tensorLocalOn_smul T ?_ z
  refine productMatrix_tensor_local T _ fun i hi => ?_
  have hx : f.symm i ∉ S := fun h =>
    hi (Finset.mem_map.mpr ⟨f.symm i,h,f.apply_symm_apply i⟩)
  exact ite_eq_left (hs _ hx)

theorem sites (n : ℕ) : Small (site (n:=n)) 1 := by
  intro j
  exact ⟨{j},by simp,fun i hi => by simpa [site] using hi⟩

end Qatlib.Papers.LindbladSim16.MainResults.LocalCases
