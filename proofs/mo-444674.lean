import OMAStatements.S_mo_444674
import Mathlib

namespace OMA.Aux_mo_444674
open scoped Matrix
open OMA.S_mo_444674

noncomputable def P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 2, -1]
noncomputable def Q : Matrix (Fin 2) (Fin 2) ℂ := !![1/3, 1/3; 2/3, -1/3]

lemma hPQ : P * Q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma hQP : Q * P = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma hPinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ

lemma hunit : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩

lemma diag2 (a b : ℂ) : Matrix.diagonal ![a, b] = !![a, 0; 0, b] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma hA (t : ℂ) : t • systemMatrix = P * Matrix.diagonal ![2*t, -t] * P⁻¹ := by
  rw [hPinv, diag2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [systemMatrix, P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma hE (t : ℂ) : NormedSpace.exp (t • systemMatrix) =
    P * Matrix.diagonal ![Complex.exp (2*t), Complex.exp (-t)] * Q := by
  rw [hA, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, hPinv]
  have : NormedSpace.exp ![2*t, -t] = ![Complex.exp (2*t), Complex.exp (-t)] := by
    funext i
    rw [Pi.coe_exp]
    fin_cases i <;> simp [Complex.exp_eq_exp_ℂ]
  rw [this]

lemma sum_coord (t : ℂ) (z₀ : Fin 2 → ℂ) :
    (NormedSpace.exp (t • systemMatrix) *ᵥ z₀) 0 + (NormedSpace.exp (t • systemMatrix) *ᵥ z₀) 1
      = Complex.exp (2*t) * (z₀ 0 + z₀ 1) := by
  rw [hE, diag2]
  simp [P, Q, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma diff_coord (t : ℂ) (z₀ : Fin 2 → ℂ) :
    2 * (NormedSpace.exp (t • systemMatrix) *ᵥ z₀) 0 - (NormedSpace.exp (t • systemMatrix) *ᵥ z₀) 1
      = Complex.exp (-t) * (2 * z₀ 0 - z₀ 1) := by
  rw [hE, diag2]
  simp [P, Q, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma exp_one (t : ℂ) : Complex.exp (-t) ^ 2 * Complex.exp (2*t) = 1 := by
  rw [sq, ← Complex.exp_add, ← Complex.exp_add]
  convert Complex.exp_zero using 2; ring

end OMA.Aux_mo_444674

theorem OMA.solution : type_of% @OMA.S_mo_444674.main := by
  intro z₀ h0
  ext z
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, rfl⟩
    unfold OMA.S_mo_444674.cubic
    rw [OMA.Aux_mo_444674.sum_coord, OMA.Aux_mo_444674.diff_coord]
    have := OMA.Aux_mo_444674.exp_one t
    calc _ = (Complex.exp (-t) ^ 2 * Complex.exp (2*t)) * ((2 * z₀ 0 - z₀ 1)^2 * (z₀ 0 + z₀ 1)) := by ring
      _ = _ := by rw [this, one_mul]
  · intro hz
    unfold OMA.S_mo_444674.cubic at hz h0
    have hv0 : 2 * z₀ 0 - z₀ 1 ≠ 0 := by
      intro h; apply h0; rw [h]; ring
    have hu0 : z₀ 0 + z₀ 1 ≠ 0 := by
      intro h; apply h0; rw [h]; ring
    have hv : 2 * z 0 - z 1 ≠ 0 := by
      intro h; apply h0; rw [← hz, h]; ring
    set v := 2 * z 0 - z 1 with hvdef
    set v₀ := 2 * z₀ 0 - z₀ 1 with hv₀def
    refine ⟨-Complex.log (v / v₀), ?_⟩
    have hq : v / v₀ ≠ 0 := div_ne_zero hv hv0
    have hb : Complex.exp (-(-Complex.log (v / v₀))) = v / v₀ := by
      rw [neg_neg, Complex.exp_log hq]
    have ha : Complex.exp (2 * -Complex.log (v / v₀)) = (v₀ / v) ^ 2 := by
      have : 2 * -Complex.log (v / v₀) = -Complex.log (v / v₀) + -Complex.log (v / v₀) := by ring
      rw [this, Complex.exp_add, Complex.exp_neg, Complex.exp_log hq]
      field_simp
    have h1 := OMA.Aux_mo_444674.sum_coord (-Complex.log (v / v₀)) z₀
    have h2 := OMA.Aux_mo_444674.diff_coord (-Complex.log (v / v₀)) z₀
    rw [hb] at h2
    rw [ha] at h1
    set w := Matrix.mulVec (NormedSpace.exp ((-Complex.log (v / v₀)) • OMA.S_mo_444674.systemMatrix)) z₀ with hw
    have e2 : 2 * w 0 - w 1 = v := by rw [h2]; field_simp; rfl
    have e1 : w 0 + w 1 = z 0 + z 1 := by
      rw [h1]
      have hsq : v ^ 2 * (z 0 + z 1) = v₀ ^ 2 * (z₀ 0 + z₀ 1) := hz
      field_simp
      linear_combination (-1 : ℂ) * hsq
    funext i
    fin_cases i
    · show w 0 = z 0
      linear_combination (e1 + e2) / 3
    · show w 1 = z 1
      linear_combination (2 * e1 - e2) / 3
