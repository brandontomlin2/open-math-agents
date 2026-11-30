import OMAStatements.S_mo_294898
import Mathlib

namespace OMA.Aux_mo_294898
open Configuration OMA.S_mo_294898

theorem card_line (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (l : L) :
    (Finset.univ.filter (fun p : P => p ∈ l)).card = ProjectivePlane.order P L + 1 := by
  rw [← ProjectivePlane.pointCount_eq P l, Configuration.pointCount, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

theorem card_inter (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (l l' : L) (h : l ≠ l') :
    (Finset.univ.filter (fun p : P => p ∈ l ∧ p ∈ l')).card = 1 := by
  rw [Finset.card_eq_one]
  obtain ⟨p, hp, hu⟩ := HasPoints.existsUnique_point P L l l' h
  exact ⟨p, by ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; exact ⟨fun hq => hu q hq, fun hq => hq ▸ hp⟩⟩

theorem sumsq (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (l l' : L) :
    ∑ p, vec P L l p * vec P L l' p =
      ((Finset.univ.filter (fun p : P => p ∈ l ∧ p ∈ l')).card : ℝ) *
        (1 / ((ProjectivePlane.order P L : ℝ) + 1)) := by
  have hpos : (0:ℝ) ≤ (ProjectivePlane.order P L : ℝ) + 1 := by positivity
  have hs : (1 / Real.sqrt ((ProjectivePlane.order P L : ℝ) + 1)) *
      (1 / Real.sqrt ((ProjectivePlane.order P L : ℝ) + 1)) =
      1 / ((ProjectivePlane.order P L : ℝ) + 1) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hpos]
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold vec
  by_cases h1 : p ∈ l <;> by_cases h2 : p ∈ l' <;> simp [h1, h2, ← mul_inv, Real.mul_self_sqrt hpos]

end OMA.Aux_mo_294898

open Configuration in
theorem OMA.solution : type_of% @OMA.S_mo_294898.main := by
  intro P L _ _ _ _ _
  have hN : (0:ℝ) < (ProjectivePlane.order P L : ℝ) + 1 := by positivity
  have hself : ∀ l : L, ∑ p, OMA.S_mo_294898.vec P L l p ^ 2 = 1 := by
    intro l
    have := OMA.Aux_mo_294898.sumsq P L l l
    simp only [pow_two]
    rw [this]
    simp only [and_self]
    rw [OMA.Aux_mo_294898.card_line]
    push_cast
    field_simp
  have hinter : ∀ l l' : L, l ≠ l' →
      ∑ p, OMA.S_mo_294898.vec P L l p * OMA.S_mo_294898.vec P L l' p =
        1 / ((ProjectivePlane.order P L : ℝ) + 1) := by
    intro l l' h
    rw [OMA.Aux_mo_294898.sumsq, OMA.Aux_mo_294898.card_inter P L l l' h]
    simp
  refine ⟨Configuration.ProjectivePlane.card_points P L, Configuration.ProjectivePlane.card_lines P L, ?_, hself, hinter⟩
  intro l l' h
  by_contra hne
  have h1 := hinter l l' hne
  have h2 := hself l
  have h3 : ∑ p, OMA.S_mo_294898.vec P L l p * OMA.S_mo_294898.vec P L l' p = 1 := by
    rw [← h2, ← h]; simp only [pow_two]
  rw [h3] at h1
  have := Configuration.ProjectivePlane.one_lt_order P L
  have h4 : (1:ℝ) < (ProjectivePlane.order P L : ℝ) := by exact_mod_cast this
  rw [eq_div_iff hN.ne'] at h1
  linarith
