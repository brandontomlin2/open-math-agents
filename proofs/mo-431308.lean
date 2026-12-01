import OMAStatements.S_mo_431308
import Mathlib

namespace OMA.Aux_mo_431308
open MeasureTheory Set Filter Topology

noncomputable def ker (n : ℕ) : ℝ → ℂ :=
  Set.indicator (Set.Ico (0:ℝ) (1/((n:ℝ)+1))) (fun _ => (((n:ℝ)+1 : ℝ) : ℂ))

lemma int_ker (n : ℕ) : (∫ t in Set.Ico (0:ℝ) 1, ker n t) = 1 := by
  have hsub : Set.Ico (0:ℝ) (1/((n:ℝ)+1)) ⊆ Set.Ico (0:ℝ) 1 := by
    intro t ht
    refine ⟨ht.1, lt_of_lt_of_le ht.2 ?_⟩
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  unfold ker
  rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    Set.inter_eq_left.2 hsub]
  simp
  rw [max_eq_left (by positivity)]
  have : ((n:ℝ)+1) ≠ 0 := by positivity
  push_cast
  field_simp

lemma int_norm_ker (n : ℕ) : (∫ t in Set.Ico (0:ℝ) 1, ‖ker n t‖) = 1 := by
  have hsub : Set.Ico (0:ℝ) (1/((n:ℝ)+1)) ⊆ Set.Ico (0:ℝ) 1 := by
    intro t ht
    refine ⟨ht.1, lt_of_lt_of_le ht.2 ?_⟩
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have : (fun t => ‖ker n t‖) = Set.indicator (Set.Ico (0:ℝ) (1/((n:ℝ)+1))) (fun _ => ((n:ℝ)+1)) := by
    funext t
    unfold ker
    by_cases h : t ∈ Set.Ico (0:ℝ) (1/((n:ℝ)+1))
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      simp
  rw [this, integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    Set.inter_eq_left.2 hsub]
  simp
  rw [max_eq_left (by positivity)]
  have : ((n:ℝ)+1) ≠ 0 := by positivity
  field_simp

lemma ker_integrable (n : ℕ) : IntegrableOn (ker n) (Set.Ico (0:ℝ) 1) := by
  unfold ker
  exact (integrable_const _).indicator measurableSet_Ico

lemma tail_zero (n : ℕ) (δ : ℝ) (h : 1/((n:ℝ)+1) ≤ δ) :
    OMA.S_mo_431308.tail ker n δ = 0 := by
  unfold OMA.S_mo_431308.tail
  refine setIntegral_eq_zero_of_forall_eq_zero ?_
  intro t ht
  have h1 : δ < |t| := ht.2.1
  have h0 : 0 ≤ t := ht.1.1
  rw [abs_of_nonneg h0] at h1
  have : t ∉ Set.Ico (0:ℝ) (1/((n:ℝ)+1)) := fun hh => by linarith [hh.2]
  unfold ker
  rw [Set.indicator_of_notMem this]
  simp

end OMA.Aux_mo_431308

theorem OMA.solution : type_of% @OMA.S_mo_431308.main := by
  refine ⟨OMA.Aux_mo_431308.ker, 1/2, ⟨OMA.Aux_mo_431308.ker_integrable,
    OMA.Aux_mo_431308.int_ker, ⟨1, fun n => (OMA.Aux_mo_431308.int_norm_ker n).le⟩, ?_⟩,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro δ hδ
    have hev : ∀ᶠ n : ℕ in Filter.atTop, 1/((n:ℝ)+1) ≤ δ := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ.1
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      refine le_trans ?_ (hN).le
      gcongr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    exact (OMA.Aux_mo_431308.tail_zero n δ hn).symm
  · intro δ hδ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hδ, Filter.eventually_ge_atTop 1] with n hn hn1
    refine (OMA.Aux_mo_431308.tail_zero n (δ n) ?_).symm
    have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have hpos : (0:ℝ) < (n:ℝ) ^ ((1:ℝ)/2) := by positivity
    have hle : (n:ℝ) ^ ((1:ℝ)/2) ≤ (n:ℝ) + 1 := by
      calc (n:ℝ) ^ ((1:ℝ)/2) ≤ (n:ℝ) ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1' (by norm_num)
        _ ≤ (n:ℝ) + 1 := by simp
    have : 1/((n:ℝ)+1) ≤ 1 / (n:ℝ) ^ ((1:ℝ)/2) :=
      one_div_le_one_div_of_le hpos hle
    exact this.trans hn.1.le
