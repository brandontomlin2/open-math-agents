import OMAStatements.S_mo_417212
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_417212.main := by
  intro n
  constructor
  · rintro ⟨a, b, h⟩
    omega
  · intro h
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · exact ⟨k, 0, by omega⟩
    · refine ⟨k - 1, 1, ?_⟩
      omega
