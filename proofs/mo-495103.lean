import OMAStatements.S_mo_495103
import Mathlib
open scoped ENNReal Pointwise

universe u

namespace OMA.Aux_mo_495103

abbrev XX : Type u := lp (fun _ : ULift.{u} ℕ => ℝ) 1

noncomputable def e (k : ℕ) : XX.{u} := lp.single 1 (ULift.up k) (((k : ℝ) + 1)⁻¹)

noncomputable def φ (n : ℕ) : StrongDual ℝ XX.{u} :=
  LinearMap.mkContinuous
    { toFun := fun x => x (ULift.up n)
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
    1 (fun x => by
      have := lp.norm_apply_le_norm one_ne_zero x (ULift.up n)
      show ‖x (ULift.up n)‖ ≤ 1 * ‖x‖
      rw [one_mul]; exact this)

lemma φ_apply (n : ℕ) (x : XX.{u}) : φ n x = x (ULift.up n) := rfl

lemma summable_of_mem (x : XX.{u}) : Summable fun n : ℕ => ‖x (ULift.up n)‖ := by
  have h := (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).1 (lp.memℓp x)
  simp only [ENNReal.toReal_one, Real.rpow_one] at h
  exact h.comp_injective ULift.up_injective

lemma wsum : OMA.S_mo_495103.WeakStarPSummable (𝕜 := ℝ) 1 (φ.{u}) := by
  intro x
  rw [memℓp_gen_iff (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, φ_apply]
  exact summable_of_mem x

lemma finite_limited (F : Finset XX.{u}) :
    OMA.S_mo_495103.IsPLimited (𝕜 := ℝ) 1 (F : Set XX.{u}) := by
  intro f hf
  have hs : ∀ x : XX.{u}, Summable fun n => ‖f n x‖ := by
    intro x
    have h := (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).1 (hf x)
    simpa only [ENNReal.toReal_one, Real.rpow_one] using h
  refine ⟨fun n => ∑ x ∈ F, ‖f n x‖, ?_, ?_⟩
  · rw [memℓp_gen_iff (by simp)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have : Summable fun n => ∑ x ∈ F, ‖f n x‖ := summable_sum (fun x _ => hs x)
    refine this.congr (fun n => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
  · intro x hx n
    exact Finset.single_le_sum (f := fun y => ‖f n y‖) (fun y _ => norm_nonneg _) hx

lemma norm_e (k : ℕ) : ‖e.{u} k‖ = ((k : ℝ) + 1)⁻¹ := by
  unfold e
  rw [lp.norm_single (by simp)]
  exact Real.norm_of_nonneg (by positivity)

lemma bounded : Bornology.IsBounded (Set.range (e.{u})) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [norm_e]
  exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])

lemma approx : ∀ ε : ℝ, 0 < ε → ∃ Hε : Set XX.{u},
    OMA.S_mo_495103.IsPLimited (𝕜 := ℝ) 1 Hε ∧
      Set.range (e.{u}) ⊆ Hε + Metric.closedBall (0 : XX.{u}) ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  classical
  refine ⟨((insert 0 ((Finset.range (K+1)).image e) : Finset XX.{u}) : Set XX.{u}),
    finite_limited _, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Set.mem_add]
  by_cases hk : k ≤ K
  · refine ⟨e k, ?_, 0, by simp [hε.le], add_zero _⟩
    simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_range, Set.mem_insert_iff,
      Set.mem_image, Set.mem_Iio]
    exact Or.inr ⟨k, by omega, rfl⟩
  · refine ⟨0, by simp, e k, ?_, zero_add _⟩
    rw [mem_closedBall_zero_iff, norm_e]
    have hKk : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : K ≤ k := by omega
      exact_mod_cast Nat.succ_le_succ this
    calc ((k : ℝ) + 1)⁻¹ ≤ ((K : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hKk
      _ = 1 / ((K : ℝ) + 1) := (one_div _).symm
      _ ≤ ε := hK.le

lemma not_limited : ¬ OMA.S_mo_495103.IsPLimited (𝕜 := ℝ) 1 (Set.range (e.{u})) := by
  intro h
  obtain ⟨α, hα, hb⟩ := h φ wsum
  have h1 : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ ≤ α n := by
    intro n
    have := hb (e n) ⟨n, rfl⟩ n
    have h2 : φ n (e n) = ((n : ℝ) + 1)⁻¹ := by
      rw [φ_apply]; unfold e; simp
    rwa [h2, Real.norm_of_nonneg (by positivity)] at this
  have hs : Summable fun n => ‖α n‖ := by
    have := (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).1 hα
    simpa only [ENNReal.toReal_one, Real.rpow_one] using this
  have hs2 : Summable fun n : ℕ => ((n : ℝ) + 1)⁻¹ :=
    Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => (h1 n).trans (le_abs_self _)) hs
  have := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ))⁻¹) 1).1 (by
    simpa using hs2)
  exact Real.not_summable_natCast_inv this

end OMA.Aux_mo_495103

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495103.main) := by
  intro h
  exact OMA.Aux_mo_495103.not_limited.{_}
    (h ℝ (lp (fun _ : ULift.{_} ℕ => ℝ) 1) 1 le_rfl ENNReal.one_lt_top _
      OMA.Aux_mo_495103.bounded OMA.Aux_mo_495103.approx)
