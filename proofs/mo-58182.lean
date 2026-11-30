import OMAStatements.S_mo_58182
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_58182.main := by
  intro c N M h
  have h' : Complex.exp c - 1 ≠ 0 := sub_ne_zero.mpr h
  have e : ∀ k : ℕ, Complex.exp ((k:ℂ)*c) = (Complex.exp c)^k := fun k => by
    rw [← Complex.exp_nat_mul]
  simp_rw [e]
  rw [Finset.sum_Ico_eq_sum_range, eq_div_iff h']
  have : ∀ m : ℕ, (∑ i ∈ Finset.range m, (Complex.exp c)^(N+i)) * (Complex.exp c - 1)
      = (Complex.exp c)^(N+m) - (Complex.exp c)^N := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  have := this (N+M+1-N)
  rw [show N + (N+M+1-N) = N+M+1 by omega] at this
  exact this
