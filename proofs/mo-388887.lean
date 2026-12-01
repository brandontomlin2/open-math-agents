import OMAStatements.S_mo_388887
import Mathlib

namespace OMA.Aux_mo_388887
open OMA.S_mo_388887

lemma zero_of_realized (f : F →+ F) (h : Realized f) : f = 0 := by
  obtain ⟨B, _, i, q, hi, hq, hker, hb⟩ := h
  ext x
  obtain ⟨b, rfl⟩ := hq x
  have h2 : 2 • b ∈ q.ker := by
    rw [AddMonoidHom.mem_ker, map_nsmul]
    generalize q b = y
    revert y; decide
  rw [hker] at h2
  obtain ⟨y, hy⟩ := h2
  have h4 : (4 : ℕ) • b = 0 := by
    have : (4 : ℕ) • b = 2 • (2 • b) := by rw [← mul_nsmul']
    rw [this, ← hy, ← map_nsmul]
    have : (2 : ℕ) • y = 0 := by clear hy; revert y; decide
    rw [this, map_zero]
  have := hb b
  have h5 : i (f (q b)) = 0 := by rw [this]; simpa using h4
  rw [← map_zero i] at h5
  simpa using hi h5

end OMA.Aux_mo_388887

theorem OMA.solution : type_of% @OMA.S_mo_388887.main := by
  refine ⟨OMA.Aux_mo_388887.zero_of_realized, ?_⟩
  intro h
  have := OMA.Aux_mo_388887.zero_of_realized _ h
  have h1 := congrArg (fun g : OMA.S_mo_388887.F →+ OMA.S_mo_388887.F => g 1) this
  revert h1; decide
