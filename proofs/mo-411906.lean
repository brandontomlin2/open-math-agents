import OMAStatements.S_mo_411906
import Mathlib

namespace OMA.Aux_411906
theorem t : (!![1, 0, 0; 0, 0, 0] : Matrix (Fin 2) (Fin 3) ℂ).rank = 1 := by
  apply le_antisymm
  · have : (!![1, 0, 0; 0, 0, 0] : Matrix (Fin 2) (Fin 3) ℂ) = Matrix.vecMulVec ![1, 0] ![1, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec]
    rw [this]; exact Matrix.rank_vecMulVec_le _ _
  · rw [Matrix.rank]
    apply Nat.succ_le_of_lt
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨(!![1, 0, 0; 0, 0, 0] : Matrix (Fin 2) (Fin 3) ℂ).mulVecLin ![1, 0, 0], LinearMap.mem_range_self _ _⟩, ?_⟩
    intro h
    have := congrArg (fun x : LinearMap.range (!![1, 0, 0; 0, 0, 0] : Matrix (Fin 2) (Fin 3) ℂ).mulVecLin => (x : Fin 2 → ℂ) 0) h
    simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at this

end OMA.Aux_411906

theorem OMA.solution : type_of% @OMA.S_mo_411906.main := by
  intro h
  have hc : (!![1, 0, 0; 0, 0, 0] : Matrix (Fin 2) (Fin 3) ℂ) ∈ OMA.S_mo_411906.cone :=
    ⟨!![1, 0, 0; 0, 0, 0], 1, OMA.Aux_411906.t, by simp⟩
  rw [← h] at hc
  simp [OMA.S_mo_411906.proposed] at hc
