import OMAStatements.S_mo_435791
import Mathlib

namespace OMA.Aux_mo_435791
open OMA.S_mo_435791

lemma ec_apply (n : ℕ) (z : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    entryConj n z i j = starRingEnd ℂ (z i j) := by
  simp [entryConj]

lemma ec_ec (n : ℕ) (z : Matrix (Fin n) (Fin n) ℂ) : entryConj n (entryConj n z) = z := by
  ext i j; simp [ec_apply]

lemma cocycle (n : ℕ) (z : Matrix (Fin n) (Fin n) ℂ) (hz : z * entryConj n z = 1)
    (s : Finset (Fin n)) :
    entryConj n (rowCandidate z s) = rowCandidate z s * z := by
  have hz' : entryConj n z * z = 1 := mul_eq_one_comm.mp hz
  have M1 : entryConj n (1 + entryConj n z) = (1 + entryConj n z) * z := by
    rw [map_add, map_one, ec_ec, add_mul, one_mul, hz', add_comm]
  have M2 : entryConj n (Complex.I • (1 - entryConj n z))
      = (Complex.I • (1 - entryConj n z)) * z := by
    rw [Matrix.smul_mul, sub_mul, one_mul, hz']
    ext i j
    simp only [ec_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp <;> ring
  ext i j
  have h1 := congrFun (congrFun M1 i) j
  have h2 := congrFun (congrFun M2 i) j
  rw [Matrix.mul_apply] at h1 h2 ⊢
  by_cases hi : i ∈ s
  · simp only [rowCandidate, Matrix.of_apply, if_pos hi, ec_apply] at h1 ⊢
    simpa [ec_apply] using h1
  · simp only [rowCandidate, Matrix.of_apply, if_neg hi, ec_apply] at h2 ⊢
    simpa [ec_apply, Matrix.smul_apply] using h2

lemma det_ne (n : ℕ) (z : Matrix (Fin n) (Fin n) ℂ) :
    ∃ s : Finset (Fin n), (rowCandidate z s).det ≠ 0 := by
  classical
  have key := (Matrix.detRowAlternating (R := ℂ) (n := Fin n)).toMultilinearMap.map_add_univ
    (fun i => (1 + entryConj n z) i) (fun i => (1 - entryConj n z) i)
  have hsum : (1 + entryConj n z) + (1 - entryConj n z) = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> norm_num
  by_contra hcon
  push_neg at hcon
  have h0 : ∀ s : Finset (Fin n), (Matrix.detRowAlternating (R := ℂ) (n := Fin n)).toMultilinearMap
      (s.piecewise (fun i => (1 + entryConj n z) i) (fun i => (1 - entryConj n z) i)) = 0 := by
    intro s
    have hv : (s.piecewise (fun i => (1 + entryConj n z) i) (fun i => (1 - entryConj n z) i))
        = (Matrix.of fun i j => (if i ∈ s then (1:ℂ) else -Complex.I) * rowCandidate z s i j) := by
      ext i j
      by_cases hi : i ∈ s
      · simp [Finset.piecewise, hi, rowCandidate]
      · simp [Finset.piecewise, hi, rowCandidate]
        rw [← mul_assoc]; simp
    have : (Matrix.detRowAlternating (R := ℂ) (n := Fin n)).toMultilinearMap
        (s.piecewise (fun i => (1 + entryConj n z) i) (fun i => (1 - entryConj n z) i))
        = Matrix.det (s.piecewise (fun i => (1 + entryConj n z) i) (fun i => (1 - entryConj n z) i) : Matrix (Fin n) (Fin n) ℂ) := rfl
    rw [this, hv, Matrix.det_mul_column, hcon s, mul_zero]
  have : (Matrix.detRowAlternating (R := ℂ) (n := Fin n)).toMultilinearMap
      ((fun i => (1 + entryConj n z) i) + (fun i => (1 - entryConj n z) i)) = 0 := by
    rw [key]; exact Finset.sum_eq_zero fun s _ => h0 s
  have h2 : Matrix.det ((1 + entryConj n z) + (1 - entryConj n z)) = 0 := this
  rw [hsum, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h2
  exact pow_ne_zero n two_ne_zero h2

end OMA.Aux_mo_435791

theorem OMA.solution : type_of% @OMA.S_mo_435791.main := by
  refine ⟨fun n z hz => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := OMA.Aux_mo_435791.det_ne n z
    exact ⟨s, hs, OMA.Aux_mo_435791.cocycle n z hz s⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_435791.rowCandidate, OMA.S_mo_435791.entryConj, Matrix.one_apply]
