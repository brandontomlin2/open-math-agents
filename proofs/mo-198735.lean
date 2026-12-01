import OMAStatements.S_mo_198735
import Mathlib

namespace OMA.Aux_mo_198735
universe u

abbrev K : Type := ℚ_[2]
abbrev T : Type := TrivSqZeroExt K K

noncomputable def A0 : Subring T :=
  (PadicInt.subring 2).comap (TrivSqZeroExt.fstHom K K K).toRingHom

lemma mem_A0 (x : T) : x ∈ A0 ↔ ‖x.fst‖ ≤ 1 := by
  simp [A0, PadicInt.mem_subring_iff]

abbrev B : Type u := ULift.{u} ↥A0

noncomputable def nrm (b : B.{u}) : ℝ := ‖b.down.1.fst‖

lemma nrm_le_one (b : B.{u}) : nrm b ≤ 1 := (mem_A0 _).1 b.down.2

lemma nrm_nonneg (b : B.{u}) : 0 ≤ nrm b := norm_nonneg _

lemma nrm_one : nrm (1 : B.{u}) = 1 := by
  simp [nrm]

lemma nrm_mul (b c : B.{u}) : nrm (b * c) = nrm b * nrm c := by
  simp only [nrm]
  rw [← norm_mul]
  rfl

lemma nrm_add (b c : B.{u}) : nrm (b + c) ≤ max (nrm b) (nrm c) := by
  simp only [nrm]
  exact Padic.nonarchimedean _ _

lemma nrm_sub (b : B.{u}) : nrm (1 - b) ≤ max 1 (nrm b) := by
  have : 1 - b = 1 + (-b) := by ring
  rw [this]
  refine (nrm_add _ _).trans ?_
  have h : nrm (-b) = nrm b := by
    simp only [nrm]
    exact norm_neg _
  rw [h, nrm_one]

lemma isUnit_of_nrm {b : B.{u}} (h : nrm b = 1) : IsUnit b := by
  have hx : b.down.1.fst ≠ 0 := by
    intro h0
    simp [nrm, h0] at h
  have hmem : (b.down.1)⁻¹ ∈ A0 := by
    rw [mem_A0, TrivSqZeroExt.fst_inv, norm_inv]
    have : ‖b.down.1.fst‖ = 1 := h
    rw [this]; norm_num
  refine IsUnit.of_mul_eq_one (ULift.up ⟨(b.down.1)⁻¹, hmem⟩) ?_
  apply ULift.ext
  apply Subtype.ext
  exact TrivSqZeroExt.mul_inv_cancel hx

lemma nrm_of_isUnit {b : B.{u}} (h : IsUnit b) : nrm b = 1 := by
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.1 h
  have h1 := congrArg nrm hc
  rw [nrm_mul, nrm_one] at h1
  have := nrm_le_one b
  have := nrm_le_one c
  have := nrm_nonneg b
  have := nrm_nonneg c
  nlinarith

lemma isLocalRing_B : IsLocalRing B.{u} := by
  have : Nontrivial B.{u} := by
    refine ⟨⟨0, 1, ?_⟩⟩
    intro h
    have := congrArg nrm h
    rw [nrm_one] at this
    simp [nrm] at this
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self ?_
  intro a
  by_cases ha : nrm a = 1
  · exact Or.inl (isUnit_of_nrm ha)
  · right
    apply isUnit_of_nrm
    have h1 : nrm a < 1 := lt_of_le_of_ne (nrm_le_one a) ha
    have h2 : nrm (1 : B.{u}) ≤ max (nrm (1 - a)) (nrm a) := by
      have := nrm_add (1 - a) a
      simpa using this
    rw [nrm_one] at h2
    have h3 := nrm_le_one (1 - a)
    rcases le_max_iff.1 h2 with h | h
    · linarith
    · linarith

lemma norm_two : ‖(2 : K)‖ = 2⁻¹ := by
  have := Padic.norm_p (p := 2)
  simpa using this

noncomputable def tt : B.{u} :=
  ULift.up ⟨TrivSqZeroExt.inl (2 : K), by
    rw [mem_A0]; simp [norm_two]; norm_num⟩

noncomputable def x0 : B.{u} :=
  ULift.up ⟨TrivSqZeroExt.inr (1 : K), by
    rw [mem_A0]; simp⟩

noncomputable def yy (n : ℕ) : B.{u} :=
  ULift.up ⟨TrivSqZeroExt.inr (((2 : K) ^ n)⁻¹), by
    rw [mem_A0]; simp⟩


lemma key {R : Type u} [CommRing R] [IsLocalRing R] (x : R) (hx : x ≠ 0)
    (hmem : ∀ n : ℕ, x ∈ (IsLocalRing.maximalIdeal R) ^ n) :
    ¬ IsNoetherianRing R ∧
    ¬ (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R)).FaithfullyFlat := by
  constructor
  · intro hN
    have h := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R)
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    have : x ∈ ⨅ i : ℕ, (IsLocalRing.maximalIdeal R) ^ i := by
      rw [Ideal.mem_iInf]; exact hmem
    rw [h] at this
    exact hx this
  · intro hf
    have hinj := hf.injective
    apply hx
    apply hinj
    rw [map_zero]
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_zero, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
    rw [Ideal.Quotient.eq_zero_iff_mem]
    simpa using hmem n

lemma tt_mem [IsLocalRing B.{u}] : (tt : B.{u}) ∈ IsLocalRing.maximalIdeal B.{u} := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro h
  have h1 := nrm_of_isUnit h
  have : nrm (tt : B.{u}) = 2⁻¹ := by
    simp [nrm, tt, norm_two]
  rw [this] at h1
  norm_num at h1

lemma x0_ne_zero : (x0 : B.{u}) ≠ 0 := by
  intro h
  have := congrArg (fun b : B.{u} => b.down.1.snd) h
  simp [x0] at this

lemma x0_eq (n : ℕ) : (x0 : B.{u}) = tt ^ n * yy n := by
  apply ULift.ext
  apply Subtype.ext
  simp [x0, tt, yy, TrivSqZeroExt.inl_pow]
  ext <;> simp [pow_ne_zero]

lemma x0_mem [IsLocalRing B.{u}] (n : ℕ) : (x0 : B.{u}) ∈ (IsLocalRing.maximalIdeal B.{u}) ^ n := by
  rw [x0_eq n]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow tt_mem n)

end OMA.Aux_mo_198735

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198735.main) := by
  intro h
  have := OMA.Aux_mo_198735.isLocalRing_B.{_}
  obtain ⟨hnn, hnff⟩ := OMA.Aux_mo_198735.key _ OMA.Aux_mo_198735.x0_ne_zero OMA.Aux_mo_198735.x0_mem
  exact hnff (h _ hnn)
