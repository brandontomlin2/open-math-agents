import OMAStatements.S_mo_135387
import Mathlib

open Matrix in
theorem OMA.Aux_mo_135387_pow (k : ℕ) : ∃ a b c d : ℕ, ((!![(5:ℂ), 2; 2, 1]) ^ (k+1) = !![(a:ℂ), b; c, d]) ∧ 6 ≤ a + d := by
  induction k with
  | zero => exact ⟨5, 2, 2, 1, by simp, by norm_num⟩
  | succ k ih =>
    obtain ⟨a, b, c, d, h, h6⟩ := ih
    refine ⟨5*a+2*b, 2*a+b, 5*c+2*d, 2*c+d, ?_, by omega⟩
    rw [pow_succ, h]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_135387.main := by
  intro U V hU hV
  subst hU hV
  have hM : (!![(1:ℂ), 2; 0, 1]) * !![1, 0; 2, 1] = !![5, 2; 2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨hM, ?_⟩
  intro k hk h
  rw [hM] at h
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨a, b, c, d, hp, h6⟩ := OMA.Aux_mo_135387_pow k'
  rw [hp] at h
  have ht := (Matrix.isNilpotent_trace_of_isNilpotent h)
  have h0 : Matrix.trace (!![(a:ℂ), b; c, d] - 1) = 0 := (isNilpotent_iff_eq_zero.mp ht)
  simp [Matrix.trace, Fin.sum_univ_two] at h0
  have : ((a + d : ℕ) : ℂ) = 2 := by push_cast; linear_combination h0
  have : a + d = 2 := by exact_mod_cast this
  omega
