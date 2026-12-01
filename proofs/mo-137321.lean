import OMAStatements.S_mo_137321
import Mathlib

open Matrix OMA.S_mo_137321

namespace OMA.Aux_mo_137321

theorem cast_feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (x : Fin n → ℤ) (h : feasible A b x) :
    (fun i => (x i : ℝ)) ∈ realPoints A b := by
  intro i
  have := h i
  have h2 : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i => (x i : ℝ))) i = (((A *ᵥ x) i : ℤ) : ℝ) := by
    simp [Matrix.mulVec, dotProduct]
  rw [h2]
  exact_mod_cast this

theorem part3 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ)
    (U V : Matrix (Fin n) (Fin m) ℝ)
    (hnn : ∀ i j, 0 ≤ U i j ∧ 0 ≤ V i j)
    (hU : U * A.map (Int.cast : ℤ → ℝ) = 1)
    (hV : V * A.map (Int.cast : ℤ → ℝ) = -1)
    (hB : ∀ i, (U *ᵥ (fun j => (b j : ℝ))) i ≤ (B : ℝ) ∧
        (V *ᵥ (fun j => (b j : ℝ))) i ≤ (B : ℝ)) :
    bounds (realPoints A b) B := by
  intro x hx i
  have hle : ∀ W : Matrix (Fin n) (Fin m) ℝ, (∀ i j, 0 ≤ W i j) →
      ∀ i, (W *ᵥ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x)) i ≤ (W *ᵥ (fun j => (b j : ℝ))) i := by
    intro W hW i
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (hW i j)
  have h1 := hle U (fun i j => (hnn i j).1) i
  have h2 := hle V (fun i j => (hnn i j).2) i
  rw [Matrix.mulVec_mulVec, hU] at h1
  rw [Matrix.mulVec_mulVec, hV] at h2
  rw [Matrix.one_mulVec] at h1
  rw [Matrix.neg_mulVec, Matrix.one_mulVec] at h2
  simp only [Pi.neg_apply] at h2
  have := (hB i).1
  have := (hB i).2
  rw [abs_le]
  constructor <;> linarith

theorem part2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (h : Bornology.IsBounded (realPoints A b)) : ∃ B : ℕ, bounds (realPoints A b) B := by
  obtain ⟨R, hR⟩ := h.exists_pos_norm_le
  obtain ⟨B, hB⟩ := exists_nat_ge R
  refine ⟨B, fun x hx i => ?_⟩
  have := hR.2 x hx
  have h3 : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
  rw [Real.norm_eq_abs] at h3
  linarith

theorem part1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ)
    (hB : bounds (realPoints A b) B) :
    search A b B = true ↔ ∃ x : Fin n → ℤ, feasible A b x := by
  unfold search
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, hw⟩
  · rintro ⟨x, hx⟩
    have hbd := hB _ (cast_feasible A b x hx)
    have hx' : ∀ i, -(B : ℤ) ≤ x i ∧ x i ≤ B := by
      intro i
      have := abs_le.mp (hbd i)
      constructor
      · exact_mod_cast this.1
      · exact_mod_cast this.2
    refine ⟨fun i => ⟨(x i + B).toNat, ?_⟩, ?_⟩
    · have := hx' i
      omega
    · have : latticePoint B (fun i => ⟨(x i + B).toNat, by have := hx' i; omega⟩) = x := by
        funext i
        have := hx' i
        simp only [latticePoint]
        omega
      rw [this]; exact hx

end OMA.Aux_mo_137321

theorem OMA.solution : type_of% @OMA.S_mo_137321.main := by
  intro m n A b
  exact ⟨fun B hB => OMA.Aux_mo_137321.part1 A b B hB, OMA.Aux_mo_137321.part2 A b,
    fun B U V hnn hU hV hB => OMA.Aux_mo_137321.part3 A b B U V hnn hU hV hB⟩
