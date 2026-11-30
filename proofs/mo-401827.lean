import OMAStatements.S_mo_401827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401827.main := by
  open OMA.S_mo_401827 in
  refine ⟨fun X _ S w => Iff.rfl, fun p => ⟨?_, ?_⟩⟩
  · constructor
    · rintro ⟨h1, h2⟩ hp
      have := h2 false (by
        intro a ha
        simp only [conditionalSet, Set.mem_setOf_eq] at ha
        rcases ha with rfl | hp'
        · exact le_rfl
        · exact absurd hp' hp)
      exact absurd this (by decide)
    · intro hnp
      refine ⟨fun a _ => by cases a <;> decide, fun b hb => ?_⟩
      by_cases hp : p
      · exact hb true (Or.inr hp)
      · exact absurd hp hnp
  · constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ha, hna⟩ := h2 false (by decide)
      cases a
      · exact absurd le_rfl hna
      · rcases ha with h | h
        · exact absurd h (by decide)
        · exact h
    · intro hp
      refine ⟨fun a _ => by cases a <;> decide, fun b hb => ⟨true, Or.inr hp, ?_⟩⟩
      cases b
      · decide
      · exact absurd (by decide) hb
