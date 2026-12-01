import OMAStatements.S_mo_361580
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_361580.main := by
  intro G X H _ _ _ φ
  constructor
  · intro hφ
    have h1 : ∀ x, φ 1 x = 1 := by
      intro x
      have := hφ 1 1 x
      simp only [mul_one, one_smul] at this
      exact left_eq_mul.mp this |>.symm ▸ rfl
    refine ⟨{ toFun := fun g => ⟨fun y => φ g (g⁻¹ • y), g⟩
              map_one' := ?_
              map_mul' := ?_ }, fun g => rfl, ?_⟩
    · apply SemidirectProduct.ext
      · funext y; simp [h1]
      · rfl
    · intro g k
      apply SemidirectProduct.ext
      · funext y
        simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
        show φ (g * k) ((g * k)⁻¹ • y) = φ g (g⁻¹ • y) * φ k (k⁻¹ • g⁻¹ • y)
        rw [hφ g k]
        have : k • (g * k)⁻¹ • y = g⁻¹ • y := by
          rw [mul_inv_rev, mul_smul, smul_smul, mul_inv_cancel, one_smul]
        have this2 : (g * k)⁻¹ • y = k⁻¹ • g⁻¹ • y := by rw [mul_inv_rev, mul_smul]
        rw [this, this2]
      · rfl
    · intro g x
      show φ g (g⁻¹ • g • x) = φ g x
      simp
  · rintro ⟨s, hr, hl⟩ g k x
    have hm := congrArg (fun t => t.left) (s.map_mul g k)
    simp only [SemidirectProduct.mul_left, hr] at hm
    have h3 : g⁻¹ • (g * k) • x = k • x := by rw [mul_smul, inv_smul_smul]
    calc φ (g * k) x = (s (g * k)).left ((g * k) • x) := (hl _ _).symm
      _ = (s g).left (g • k • x) * (s k).left (k • x) := by
        rw [hm]
        show (s g).left ((g * k) • x) * (s k).left (g⁻¹ • (g * k) • x) = _
        rw [h3, mul_smul]
      _ = φ g (k • x) * φ k x := by rw [hl, hl]
