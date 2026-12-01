import OMAStatements.S_mo_265674
import Mathlib

namespace OMA.Aux_mo265674
open OMA.S_mo_265674

def stk {α : Type} {p q : ℕ} (a : Fin p → α) (c : Fin q → α) (d : Fin q → α) : Fin (p + q + q) → α :=
  Fin.addCases (Fin.addCases a c) d

end OMA.Aux_mo265674

theorem OMA.solution : type_of% @OMA.S_mo_265674.main := by
  intro n m p q A B b C D γ
  refine ⟨Matrix.of (OMA.Aux_mo265674.stk (fun i => A i) (fun i => C i) (fun i => -C i)),
    Matrix.of (OMA.Aux_mo265674.stk (fun i => B i) (fun i => D i) (fun i => -D i)),
    OMA.Aux_mo265674.stk b γ (fun i => -γ i), ?_⟩
  ext ⟨x, y⟩
  simp only [OMA.S_mo_265674.feas, Set.mem_ofPred_eq, Pi.le_def, Pi.add_apply]
  rw [Fin.forall_fin_add, Fin.forall_fin_add]
  simp [OMA.Aux_mo265674.stk, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : ∀ j, ∑ x_1, C j x_1 * x x_1 + ∑ x, D j x * (y x : ℝ) = γ j := by
      intro j
      have := congrFun h2 j
      simpa [Matrix.mulVec, dotProduct] using this
    exact ⟨⟨h1, fun j => (h2' j).le⟩, fun j => by linarith [h2' j]⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, funext fun j => ?_⟩
    have a1 := h2 j
    have a2 := h3 j
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
    apply le_antisymm <;> linarith
