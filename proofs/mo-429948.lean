import OMAStatements.S_mo_429948
import Mathlib

namespace OMA.Aux_mo_429948
open MeasureTheory Set

theorem vol_bound (q : ℕ → ℚ) (n : ℕ) :
    volume (⋃ i : ℕ, Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
        ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  refine (measure_iUnion_le _).trans ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs : HasSum (fun i : ℕ => 2 / (2 ^ (i + 2) * ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) := by
    have h := (hasSum_geometric_two.mul_left (1 / (2 * ((n : ℝ) + 1))))
    have e : ∀ i : ℕ, 1 / (2 * ((n : ℝ) + 1)) * (1 / 2) ^ i = 2 / (2 ^ (i + 2) * ((n : ℝ) + 1)) := by
      intro i
      rw [one_div_pow, pow_add]
      field_simp
    simp only [e] at h
    have e2 : 1 / (2 * ((n : ℝ) + 1)) * 2 = 1 / ((n : ℝ) + 1) := by field_simp
    rwa [e2] at h
  have hnn : ∀ i : ℕ, 0 ≤ 2 / (2 ^ (i + 2) * ((n : ℝ) + 1)) := fun i => by positivity
  have h2 : ∀ i : ℕ, volume (Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
        ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))) = ENNReal.ofReal (2 / (2 ^ (i + 2) * ((n : ℝ) + 1))) := by
    intro i
    rw [Real.volume_Ioo]
    congr 1
    ring_nf
  simp only [h2]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs.summable, hs.tsum_eq]

theorem main_aux : ∀ q : ℕ → ℚ, Function.Surjective q →
    let G : Set ℝ := ⋂ n : ℕ, ⋃ i : ℕ,
      Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
        ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
    IsGδ G ∧ volume G = 0 ∧ Dense (G \ Set.range ((↑) : ℚ → ℝ)) := by
  intro q hq G
  set U : ℕ → Set ℝ := fun n => ⋃ i : ℕ,
      Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
        ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1))) with hU
  have hopen : ∀ n, IsOpen (U n) := fun n => isOpen_iUnion fun i => isOpen_Ioo
  have hdense : ∀ n, Dense (U n) := by
    intro n
    refine Rat.denseRange_cast.mono ?_
    rintro _ ⟨r, rfl⟩
    obtain ⟨i, rfl⟩ := hq r
    simp only [hU, mem_iUnion]
    refine ⟨i, ?_⟩
    have : (0 : ℝ) < 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)) := by positivity
    constructor <;> linarith
  refine ⟨IsGδ.iInter_of_isOpen hopen, ?_, ?_⟩
  · refine le_antisymm ?_ zero_le
    have ht : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    refine ge_of_tendsto' ht fun n => ?_
    exact (measure_mono (iInter_subset U n)).trans (vol_bound q n)
  · have : G \ Set.range ((↑) : ℚ → ℝ) = ⋂ k : ℕ ⊕ ℚ, Sum.elim U (fun r : ℚ => ({(r : ℝ)}ᶜ : Set ℝ)) k := by
      ext x
      simp [G, U, Set.mem_iInter, Set.mem_diff, forall_and, eq_comm]
    rw [this]
    refine dense_iInter_of_isOpen (fun k => ?_) (fun k => ?_)
    · rcases k with n | r
      · exact hopen n
      · exact isOpen_compl_singleton
    · rcases k with n | r
      · exact hdense n
      · exact dense_compl_singleton _

end OMA.Aux_mo_429948

theorem OMA.solution : type_of% @OMA.S_mo_429948.main := fun q hq => OMA.Aux_mo_429948.main_aux q hq
