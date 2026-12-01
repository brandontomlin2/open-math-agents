import OMAStatements.S_mo_75039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_75039.main := by
  constructor
  · intro i k h1 h2 h3 h4 h5
    interval_cases i <;> interval_cases k <;> omega
  · exact ⟨4, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
