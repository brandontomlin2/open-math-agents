import OMAStatements.S_mo_392342

theorem OMA.solution : type_of% @OMA.S_mo_392342.main := by
  intro h
  have key : ∀ g : ({0} : Set (Fin 1 → ℝ)) → ℝ, ⨆ t, g t = g ⟨0, rfl⟩ := by
    intro g
    have : g = fun _ => g ⟨0, rfl⟩ := by
      funext t
      congr 1
      exact Subtype.ext t.2
    rw [this]
    exact ciSup_const
  have := h 1 {0} Bornology.isBounded_singleton (Set.singleton_nonempty _) (fun _ _ => 1)
    (fun i => (LipschitzWith.const 1).weaken zero_le) (fun x => x) (fun x hx => hx)
    (fun a _ b _ hab => hab) (convexOn_id (convex_Ici 0))
  simp only [key] at this
  simp at this
  have e : ∀ x : Fin 1 → Bool, |(if x 0 = true then (1:ℝ) else -1)| = 1 := by
    intro x; split_ifs <;> simp
  simp [e] at this
  norm_num at this
