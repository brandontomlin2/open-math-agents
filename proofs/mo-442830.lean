import OMAStatements.S_mo_442830
import Mathlib

namespace OMA.Aux_mo_442830

lemma deriv_aux (r : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (s : ℂ) ^ 2 / 2))
      (-Complex.I * (r : ℂ) * Complex.exp (-Complex.I * (r : ℂ) ^ 2 / 2)) r := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => -Complex.I * (s : ℂ) ^ 2 / 2)
      (-Complex.I * (2 * (r : ℂ) ^ 1 * 1) / 2) r :=
    ((h1.pow 2).const_mul (-Complex.I)).div_const 2
  have h3 := h2.cexp
  convert h3 using 1
  ring

lemma unit_aux (t : ℝ) :
    Complex.exp (-Complex.I * (t : ℂ) ^ 2 / 2) *
      (starRingEnd ℂ) (Complex.exp (-Complex.I * (t : ℂ) ^ 2 / 2)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have : -Complex.I * (t : ℂ) ^ 2 / 2 + (starRingEnd ℂ) (-Complex.I * (t : ℂ) ^ 2 / 2) = 0 := by
    simp [map_div₀, map_ofNat]
    ring
  rw [this, Complex.exp_zero]

lemma ne_aux : Complex.exp (-Complex.I * ((1 + 1 : ℝ) : ℂ) ^ 2 / 2) ≠
    Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) ^ 2 / 2) * Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) ^ 2 / 2) := by
  intro h
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  push_cast at hn
  have him := congrArg Complex.im hn
  norm_num at him
  have hpi := Real.pi_gt_three
  rcases lt_trichotomy n 0 with h0 | h0 | h0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    nlinarith
  · subst h0
    norm_num at him
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
    nlinarith

end OMA.Aux_mo_442830

open OMA.Aux_mo_442830 in
theorem OMA.solution : type_of% @OMA.S_mo_442830.main := by
  intro h
  have key := h 1 Set.univ (fun r => Matrix.of fun _ _ => (r : ℂ))
    (fun t => Matrix.of fun _ _ => Complex.exp (-Complex.I * (t : ℂ) ^ 2 / 2))
    (Set.mem_univ _) ?_ ?_ ?_ ?_
  · have h2 := (key.2 1 (Set.mem_univ _) 1 (Set.mem_univ _) (Set.mem_univ _))
    have h3 := congrFun (congrFun h2 0) 0
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton] at h3
    exact ne_aux h3
  · intro r
    ext i j
    simp [Matrix.conjTranspose_apply]
  · intro t _
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    · rw [mul_comm]; convert unit_aux t using 4 <;> ring
    · convert unit_aux t using 4 <;> ring
  · ext i j
    fin_cases i; fin_cases j
    simp
  · intro t _ r _ i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton]
    exact (deriv_aux r).hasDerivWithinAt.congr_deriv (by ring)
