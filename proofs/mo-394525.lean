import OMAStatements.S_mo_394525
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_394525.main := by
  intro X G K _ _ _ _
  classical
  let r : X → X → Prop := fun x y =>
    Quotient.mk (MulAction.orbitRel K (Quotient (MulAction.orbitRel G X)))
            (Quotient.mk (MulAction.orbitRel G X) x) =
          Quotient.mk (MulAction.orbitRel K (Quotient (MulAction.orbitRel G X)))
            (Quotient.mk (MulAction.orbitRel G X) y)
  let H : Subgroup (Equiv.Perm X) :=
    { carrier := {σ | ∀ x, r (σ x) x}
      mul_mem' := by
        intro a b ha hb x
        exact Eq.trans (ha (b x)) (hb x)
      one_mem' := fun x => rfl
      inv_mem' := by
        intro a ha x
        have h := ha (a⁻¹ x)
        have e : a (a⁻¹ x) = x := by simp
        rw [e] at h
        exact h.symm }
  refine ⟨H, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨h, hh⟩
    have := h.2 x
    rw [← hh]; exact this.symm
  · intro hxy
    refine ⟨⟨Equiv.swap x y, fun z => ?_⟩, Equiv.swap_apply_left x y⟩
    by_cases h1 : z = x
    · subst h1; rw [Equiv.swap_apply_left]; exact hxy.symm
    · by_cases h2 : z = y
      · subst h2; rw [Equiv.swap_apply_right]; exact hxy
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
