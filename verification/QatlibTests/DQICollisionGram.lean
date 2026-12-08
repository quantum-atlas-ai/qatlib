module

import Qatlib.Papers.DQIOptim24.MainResults.BinaryCollisionGram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.DQIOptim24.MainResults.Source
open Qatlib.Papers.DQIOptim24

private theorem shell0 : shell (ZMod 2) 1 0 = {0} := by decide
private theorem shell1 : shell (ZMod 2) 1 1 = {1} := by decide

example : normSqFn (idealState (0 : Matrix (Fin 1) (Fin 0) (ZMod 2))
    (fun y => sign2C (dot2 0 y)) (L := 1) (fun _ => 1)) = 4 := by
  rw [binary_dqi_normSq_eq_collisionGram]
  have hsyn (a : Fin 1 → ZMod 2) :
      syndrome (0 : Matrix (Fin 1) (Fin 0) (ZMod 2)) a = 0 :=
    Subsingleton.elim _ _
  have hM (i j : Fin (1 + 1)) :
      Mmatrix (0 : Matrix (Fin 1) (Fin 0) (ZMod 2)) 0 1 i j = 1 := by
    fin_cases i <;> fin_cases j <;>
      norm_num [Mmatrix, shell0, shell1, hsyn, sign2, dot2]
  norm_num [quadForm, hM]
