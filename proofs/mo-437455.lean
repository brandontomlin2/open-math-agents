import OMAStatements.S_mo_437455
import Mathlib
namespace OMA.Aux_mo437455

lemma exists_n (c : ℝ) (hc : 0 < c) : ∃ n : ℕ, 1 < n ∧ 2 * c * Real.log n < n := by
  refine ⟨⌈16 * c ^ 2⌉₊ + 2, by omega, ?_⟩
  set n : ℕ := ⌈16 * c ^ 2⌉₊ + 2 with hn
  have h1 : (16 * c ^ 2 : ℝ) < n := by
    have := Nat.le_ceil (16 * c ^ 2)
    rw [hn]; push_cast; linarith
  have hn0 : (0:ℝ) < n := by positivity
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have h4 : 4 * c < Real.sqrt n := by
    rw [Real.lt_sqrt (by positivity)]; nlinarith
  have hl : Real.log (Real.sqrt n) ≤ Real.sqrt n - 1 := Real.log_le_sub_one_of_pos hs
  have hl2 : Real.log n = 2 * Real.log (Real.sqrt n) := by
    conv_lhs => rw [← hss]
    rw [Real.log_mul hs.ne' hs.ne']; ring
  have hlpos : 0 ≤ Real.log (Real.sqrt n) ∨ True := Or.inr trivial
  have : Real.log n < 2 * Real.sqrt n := by rw [hl2]; linarith
  nlinarith

lemma rhs_lt (n : ℕ) (hn : 0 < n) (f : Finset (Finset (Fin n)))
    (hf : ∀ s ∈ f, s.Nonempty) :
    ∑ A : Finset (Fin n), (if (f ∩ A.powerset).card = 0 then 0 else
      (1/2:ℝ) ^ A.card * (1 - 1/2) ^ (n - A.card)) < 1 := by
  have hterm : ∀ A : Finset (Fin n), (if (f ∩ A.powerset).card = 0 then 0 else
      (1/2:ℝ) ^ A.card * (1 - 1/2) ^ (n - A.card)) ≤ if A = ∅ then 0 else (1/2:ℝ)^n := by
    intro A
    by_cases hA : A = ∅
    · subst hA
      have : (f ∩ (∅ : Finset (Fin n)).powerset).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro s hs
        rw [Finset.mem_inter, Finset.mem_powerset, Finset.subset_empty] at hs
        exact (Finset.not_nonempty_empty (hs.2 ▸ hf s hs.1))
      rw [if_pos this]; simp
    · have hc : A.card ≤ n := by simpa using Finset.card_le_univ A
      have : (1/2:ℝ) ^ A.card * (1 - 1/2) ^ (n - A.card) = (1/2:ℝ)^n := by
        rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, ← pow_add]
        congr 1; omega
      simp only [hA, if_false, this]
      split_ifs <;> simp
  calc _ ≤ ∑ A : Finset (Fin n), (if A = ∅ then 0 else (1/2:ℝ)^n) := Finset.sum_le_sum (fun A _ => hterm A)
    _ < 1 := by
      have : ∑ A : Finset (Fin n), (if A = ∅ then 0 else (1/2:ℝ)^n) = ((2:ℝ)^n - 1) * (1/2)^n := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
        have : (Finset.univ.filter (fun A : Finset (Fin n) => ¬ A = ∅)) = Finset.univ.erase ∅ := by
          ext A; simp
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      rw [this]
      have hp : (0:ℝ) < (2:ℝ)^n := by positivity
      have : ((2:ℝ)^n - 1) * (1/2)^n = 1 - (1/2)^n := by
        rw [one_div, inv_pow]; field_simp
      rw [this]
      have : (0:ℝ) < (1/2)^n := by positivity
      linarith

end OMA.Aux_mo437455


theorem OMA.solution : type_of% @OMA.S_mo_437455.main := by
  rintro ⟨c, hc, h⟩
  obtain ⟨n, hn1, hnc⟩ := OMA.Aux_mo437455.exists_n c hc
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
  set f : Finset (Finset (Fin n)) := Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))) with hfdef
  obtain ⟨g, hg1, hg2⟩ := h n hn1 (1/2) (by norm_num) (by norm_num) f
  have hR := OMA.Aux_mo437455.rhs_lt n (by omega) f (by
    intro s hs
    simp only [hfdef, Finset.mem_image, Finset.mem_univ, true_and] at hs
    obtain ⟨i, rfl⟩ := hs
    exact Finset.singleton_nonempty i)
  set q : ℝ := 1/2 / (c * Real.log n) with hq
  have hqpos : 0 < q := by positivity
  have hL : 1 ≤ ∑ B ∈ g, q ^ B.card := by
    by_cases h0 : (∅ : Finset (Fin n)) ∈ g
    · calc (1:ℝ) = q ^ (∅ : Finset (Fin n)).card := by simp
        _ ≤ _ := Finset.single_le_sum (f := fun B : Finset (Fin n) => q ^ B.card)
              (fun B _ => by positivity) h0
    · have hsub : f ⊆ g := by
        intro s hs
        have hs' := hs
        simp only [hfdef, Finset.mem_image, Finset.mem_univ, true_and] at hs'
        obtain ⟨i, rfl⟩ := hs'
        obtain ⟨B, hB, hBs⟩ := hg1 _ hs
        rcases Finset.subset_singleton_iff.mp hBs with rfl | rfl
        · exact absurd hB h0
        · exact hB
      have h1 : ∑ B ∈ f, q ^ B.card ≤ ∑ B ∈ g, q ^ B.card :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun B _ _ => by positivity)
      have h2 : ∑ B ∈ f, q ^ B.card = n * q := by
        rw [hfdef, Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
        simp
      have h3 : 1 < (n:ℝ) * q := by
        rw [hq, mul_div_assoc']
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      linarith
  linarith
