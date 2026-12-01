import OMAStatements.S_mo_306159
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306159.main) := by
  intro h
  have key := h (Fin 4) (fun _ => 1 / 4) (fun _ => by norm_num) (by simp [Fin.sum_univ_four])
    ![-3, -1, 1, 3] ![1, -1, -1, 1] ![1, -1, 1, -1]
    (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num at hab)
    (by simp [Fin.sum_univ_four])
    (by simp [Fin.sum_univ_four])
    (by simp [Fin.sum_univ_four])
  obtain ⟨A, B, hAB⟩ := key
  have h0 := hAB 0
  have h1 := hAB 1
  have h2 := hAB 2
  have h3 := hAB 3
  simp at h0 h1 h2 h3
  linarith
