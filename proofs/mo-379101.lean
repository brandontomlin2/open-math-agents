import OMAStatements.S_mo_379101
import Mathlib

namespace OMA.Aux_mo_379101

lemma J1 (s : ℝ) (hs : 1 ≤ s) : ∫ t in (1:ℝ)..s, (t ^ 2)⁻¹ ≤ 1 := by
  have : ∫ t in (1:ℝ)..s, (t ^ 2)⁻¹ = (-s⁻¹) - (-(1:ℝ)⁻¹) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -t⁻¹)
    · intro x hx
      rw [Set.uIcc_of_le hs] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have := (hasDerivAt_inv hx0).neg
      exact this.congr_deriv (by ring)
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.inv₀ (by fun_prop)
      intro x hx
      rw [Set.uIcc_of_le hs] at hx
      have : x ≠ 0 := by linarith [hx.1]
      positivity
  rw [this]
  have : 0 ≤ s⁻¹ := by positivity
  norm_num; linarith

lemma J2 (s : ℝ) (hs : 1 ≤ s) : ∫ t in (1:ℝ)..s, Real.exp (-t) ≤ 1 := by
  have : ∫ t in (1:ℝ)..s, Real.exp (-t) = (-Real.exp (-s)) - (-Real.exp (-1)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -Real.exp (-t))
    · intro x hx
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
      have := (h1.exp).neg
      exact this.congr_deriv (by ring)
    · apply Continuous.intervalIntegrable; fun_prop
  rw [this]
  have h1 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have h2 : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
  linarith

lemma J3 (s : ℝ) (hs : 1 ≤ s) : ∫ t in (1:ℝ)..s, Real.exp (-(s - t)) ≤ 1 := by
  have : ∫ t in (1:ℝ)..s, Real.exp (-(s - t)) = Real.exp (-(s - s)) - Real.exp (-(s - 1)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => Real.exp (-(s - t)))
    · intro x hx
      have h1 : HasDerivAt (fun t : ℝ => -(s - t)) 1 x := by
        have := ((hasDerivAt_id x).const_sub s).neg
        exact this.congr_deriv (by ring)
      have := h1.exp
      exact this.congr_deriv (by ring)
    · apply Continuous.intervalIntegrable; fun_prop
  rw [this]
  have h1 : Real.exp (-(s - 1)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h2 := Real.exp_pos (-(s - 1))
  simp only [sub_self, neg_zero, Real.exp_zero]; linarith

lemma I (a s : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs : 1 ≤ s) :
    ∫ t in (1:ℝ)..s, (a + Real.exp (-(s - t))) * ((a + Real.exp (-t)) / t ^ 2)
      ≤ 3 * (a + Real.exp (-s)) := by
  have hint : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 1 s) → IntervalIntegrable f MeasureTheory.volume 1 s := by
    intro f hf
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hs]
  have hcont1 : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc 1 s) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    have : x ≠ 0 := by linarith [hx.1]
    positivity
  have hb : ∫ t in (1:ℝ)..s, (a + Real.exp (-(s - t))) * ((a + Real.exp (-t)) / t ^ 2)
      ≤ ∫ t in (1:ℝ)..s, (a * (t ^ 2)⁻¹ + a * Real.exp (-t) + a * Real.exp (-(s - t))
          + Real.exp (-s) * (t ^ 2)⁻¹) := by
    apply intervalIntegral.integral_mono_on hs
    · apply hint
      apply ContinuousOn.mul (by fun_prop)
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx
      have : x ≠ 0 := by linarith [hx.1]
      positivity
    · apply hint
      have := hcont1
      fun_prop
    · intro t ht
      have ht1 : 1 ≤ t := ht.1
      have hi : (t ^ 2)⁻¹ ≤ 1 := by
        apply inv_le_one_of_one_le₀; nlinarith
      have hi0 : 0 ≤ (t ^ 2)⁻¹ := by positivity
      have e1 : Real.exp (-(s - t)) * Real.exp (-t) = Real.exp (-s) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 := Real.exp_pos (-(s - t))
      have e3 := Real.exp_pos (-t)
      have : (a + Real.exp (-(s - t))) * ((a + Real.exp (-t)) / t ^ 2)
          = (a + Real.exp (-(s - t))) * (a + Real.exp (-t)) * (t ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]; ring
      rw [this]
      have : (a + Real.exp (-(s - t))) * (a + Real.exp (-t)) =
          a * a + a * Real.exp (-t) + a * Real.exp (-(s - t)) + Real.exp (-s) := by
        rw [← e1]; ring
      rw [this]
      have h1 : a * a ≤ a := by nlinarith
      have h2 : a * Real.exp (-t) * (t ^ 2)⁻¹ ≤ a * Real.exp (-t) := by
        have : 0 ≤ a * Real.exp (-t) := by positivity
        nlinarith
      have h3 : a * Real.exp (-(s - t)) * (t ^ 2)⁻¹ ≤ a * Real.exp (-(s - t)) := by
        have : 0 ≤ a * Real.exp (-(s - t)) := by positivity
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h1 hi0, Real.exp_pos (-s)]
  refine hb.trans ?_
  have i1 := hint (fun t : ℝ => (t ^ 2)⁻¹) hcont1
  have i2 := hint (fun t : ℝ => Real.exp (-t)) (by fun_prop)
  have i3 := hint (fun t : ℝ => Real.exp (-(s - t))) (by fun_prop)
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · have := J1 s hs
    have := J2 s hs
    have := J3 s hs
    have e := Real.exp_pos (-s)
    nlinarith [mul_le_mul_of_nonneg_left (J1 s hs) ha0, mul_le_mul_of_nonneg_left (J2 s hs) ha0,
      mul_le_mul_of_nonneg_left (J3 s hs) ha0, mul_le_mul_of_nonneg_left (J1 s hs) e.le]
  all_goals first
    | exact (i1.const_mul _)
    | exact (i2.const_mul _)
    | exact (i3.const_mul _)
    | exact ((i1.const_mul _).add (i2.const_mul _))
    | exact (((i1.const_mul _).add (i2.const_mul _)).add (i3.const_mul _))


lemma K (C a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (Y : ℝ → ℝ) (hY : ContinuousOn Y (Set.Ici 1))
    (s : ℝ) (hs : 1 ≤ s) (M : ℝ) (hM : 0 ≤ M)
    (hbd : ∀ t ∈ Set.Icc 1 s, Y t ≤ M * ((a + Real.exp (-t)) / t ^ 2))
    (h : Y s - 1 / (100 * s ^ 2) * (∫ t in (1 : ℝ)..s, (a + Real.exp (-(s - t))) * Y t)
            ≤ C * ((a + Real.exp (-s)) / s ^ 2) * Y 1) :
    Y s ≤ (3 / 100 * M + C * Y 1) * ((a + Real.exp (-s)) / s ^ 2) := by
  have hcY : ContinuousOn Y (Set.Icc 1 s) := hY.mono (fun x hx => hx.1)
  have hg : ContinuousOn (fun t : ℝ => (a + Real.exp (-t)) / t ^ 2) (Set.Icc 1 s) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have : x ≠ 0 := by linarith [hx.1]
    positivity
  have hint : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 1 s) →
      IntervalIntegrable f MeasureTheory.volume 1 s := by
    intro f hf
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hs]
  have hmono : ∫ t in (1 : ℝ)..s, (a + Real.exp (-(s - t))) * Y t ≤
      ∫ t in (1 : ℝ)..s, M * ((a + Real.exp (-(s - t))) * ((a + Real.exp (-t)) / t ^ 2)) := by
    apply intervalIntegral.integral_mono_on hs
    · apply hint
      exact ContinuousOn.mul (by fun_prop) hcY
    · apply hint
      exact ContinuousOn.mul (by fun_prop) (ContinuousOn.mul (by fun_prop) hg)
    · intro t ht
      have := hbd t ht
      have e := Real.exp_pos (-(s - t))
      calc (a + Real.exp (-(s - t))) * Y t
          ≤ (a + Real.exp (-(s - t))) * (M * ((a + Real.exp (-t)) / t ^ 2)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
  rw [intervalIntegral.integral_const_mul] at hmono
  have hI := I a s ha0 ha1 hs
  have hs2 : 0 < s ^ 2 := by positivity
  have e0 := Real.exp_pos (-s)
  have h1 : ∫ t in (1 : ℝ)..s, (a + Real.exp (-(s - t))) * Y t ≤ M * (3 * (a + Real.exp (-s))) :=
    hmono.trans (mul_le_mul_of_nonneg_left hI hM)
  have h2 : 1 / (100 * s ^ 2) * (∫ t in (1 : ℝ)..s, (a + Real.exp (-(s - t))) * Y t)
      ≤ 3 / 100 * M * ((a + Real.exp (-s)) / s ^ 2) := by
    calc _ ≤ 1 / (100 * s ^ 2) * (M * (3 * (a + Real.exp (-s)))) := by
          apply mul_le_mul_of_nonneg_left h1; positivity
      _ = _ := by ring
  have : (3 / 100 * M + C * Y 1) * ((a + Real.exp (-s)) / s ^ 2)
      = 3 / 100 * M * ((a + Real.exp (-s)) / s ^ 2) + C * ((a + Real.exp (-s)) / s ^ 2) * Y 1 := by ring
  linarith

end OMA.Aux_mo_379101

open OMA.Aux_mo_379101 in
theorem OMA.solution : type_of% @OMA.S_mo_379101.main := by
  intro C hC
  refine ⟨2 * C, by positivity, ?_⟩
  intro α hα0 hα1 Y hY hnn h T hT
  set a := α ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by nlinarith
  set g : ℝ → ℝ := fun t => (a + Real.exp (-t)) / t ^ 2 with hgdef
  have hgpos : ∀ t, 1 ≤ t → 0 < g t := by
    intro t ht
    have : 0 < t := by linarith
    simp only [hgdef]; positivity
  have hgc : ContinuousOn g (Set.Icc 1 T) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have : x ≠ 0 := by linarith [hx.1]
    positivity
  have hrc : ContinuousOn (fun t => Y t / g t) (Set.Icc 1 T) :=
    (hY.mono (fun x hx => hx.1)).div hgc (fun x hx => (hgpos x hx.1).ne')
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hT) hrc
  set M := Y t0 / g t0 with hM
  have hM0 : 0 ≤ M := div_nonneg (hnn t0 ht0.1) (hgpos t0 ht0.1).le
  have hbd : ∀ t ∈ Set.Icc 1 t0, Y t ≤ M * g t := by
    intro t ht
    have h1 : Y t / g t ≤ M := hmax (⟨ht.1, ht.2.trans ht0.2⟩ : t ∈ Set.Icc 1 T)
    have := hgpos t ht.1
    rwa [div_le_iff₀ this] at h1
  have hK := K C a ha0 ha1 Y hY t0 ht0.1 M hM0 hbd (h t0 ht0.1)
  have hg0 := hgpos t0 ht0.1
  have hMle : M ≤ 3 / 100 * M + C * Y 1 := by
    have : Y t0 ≤ (3 / 100 * M + C * Y 1) * g t0 := hK
    rw [hM, div_le_iff₀ hg0]; exact this
  have hY1 := hnn 1 le_rfl
  have hMfin : M ≤ 2 * C * Y 1 := by nlinarith [mul_nonneg hC.le hY1]
  have hT' : Y T / g T ≤ M := hmax (⟨hT, le_rfl⟩ : T ∈ Set.Icc 1 T)
  rw [div_le_iff₀ (hgpos T hT)] at hT'
  have : M * g T ≤ 2 * C * Y 1 * g T := mul_le_mul_of_nonneg_right hMfin (hgpos T hT).le
  calc Y T ≤ M * g T := hT'
    _ ≤ 2 * C * Y 1 * g T := this
    _ = 2 * C * g T * Y 1 := by ring
