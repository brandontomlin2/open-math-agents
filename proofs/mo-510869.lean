import OMAStatements.S_mo_510869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510869.main := by
  refine ⟨-40, 40, -1, by norm_num, by norm_num, by norm_num, ⟨40, by norm_num⟩, ?_, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
  · rintro ⟨r, hr⟩
    have h := Rat.isSquare_iff.mp ⟨r, hr⟩
    obtain ⟨⟨a, ha⟩, _⟩ := h
    have h40 : ((40 : ℚ).num) = 40 := by norm_num
    rw [h40] at ha
    have h1 : a ≤ 7 := by nlinarith
    have h2 : -7 ≤ a := by nlinarith
    interval_cases a <;> omega
  · rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]
