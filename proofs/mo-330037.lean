import OMAStatements.S_mo_330037
import Mathlib

namespace OMA.Aux_mo_330037

lemma pow4 (j : ℕ) : ∃ m : ℕ, 4 ^ (3 ^ j) = 1 + 3 ^ (j + 1) * m ∧ ¬ 3 ∣ m := by
  induction j with
  | zero => exact ⟨1, by norm_num, by omega⟩
  | succ j ih =>
    obtain ⟨m, hm, hn⟩ := ih
    refine ⟨m + 3 * (3 ^ j * m ^ 2 + 3 ^ j * 3 ^ j * m ^ 3), ?_, ?_⟩
    · rw [pow_succ 3 j, pow_mul, hm]; ring
    · generalize (3 ^ j * m ^ 2 + 3 ^ j * 3 ^ j * m ^ 3) = t
      omega

lemma gen (k : ℕ) (x : (ZMod (3 ^ (k + 1)))ˣ) (hx : (x : ZMod (3 ^ (k + 1))) = ((2 : ℕ) : ZMod (3 ^ (k + 1)))) :
    Subgroup.zpowers x = ⊤ := by
  have hpow : ∀ j : ℕ, x ^ j = 1 ↔ ((2 : ℕ) : ZMod (3 ^ (k + 1))) ^ j = 1 := by
    intro j
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, hx]
  have hcard : Nat.card (ZMod (3 ^ (k + 1)))ˣ = 3 ^ k * 2 := by
    have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_three]
  have hord : orderOf x = 3 ^ k * 2 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
    · rw [← hcard]; exact pow_card_eq_one'
    · intro q hq hqd
      rw [Ne, hpow]
      rcases (Nat.Prime.dvd_mul hq).mp hqd with h3 | h2
      · have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3)
        subst hq3
        have hk : k ≠ 0 := by
          rintro rfl
          omega
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have hdiv : 3 ^ (j + 1) * 2 / 3 = 2 * 3 ^ j := by
          rw [pow_succ]; omega
        rw [hdiv]
        intro h
        obtain ⟨m, hm, hn⟩ := pow4 j
        have h2 : ((2 : ℕ) : ZMod (3 ^ (j + 1 + 1))) ^ (2 * 3 ^ j) = ((4 ^ (3 ^ j) : ℕ) : ZMod (3 ^ (j + 1 + 1))) := by
          rw [pow_mul]; push_cast; norm_num
        rw [h2, hm] at h
        push_cast at h
        have h0 : (((3 ^ (j + 1) * m : ℕ)) : ZMod (3 ^ (j + 1 + 1))) = 0 := by
          push_cast
          simpa using h
        rw [ZMod.natCast_eq_zero_iff] at h0
        rw [pow_succ 3 (j + 1)] at h0
        exact hn ((Nat.mul_dvd_mul_iff_left (by positivity)).mp h0)
      · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
        subst hq2
        have hdiv : 3 ^ k * 2 / 2 = 3 ^ k := by omega
        rw [hdiv]
        intro h
        have h' := congrArg (ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero k)) (ZMod 3)) h
        rw [map_pow, map_natCast, map_one] at h'
        have e : ((2 : ℕ) : ZMod 3) = -1 := by decide
        rw [e, Odd.neg_one_pow (Odd.pow (by decide))] at h'
        revert h'
        decide
  rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, hord, hcard]

end OMA.Aux_mo_330037

namespace OMA.Aux_mo_330037
open OMA.S_mo_330037

lemma val_residue (p : ℕ) [Fact p.Prime] (n : ℕ) (u : (PadicInt p)ˣ) (g : ℕ)
    (hu : (u : PadicInt p) = (g : PadicInt p)) :
    ((unitResidue p n u : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) = (g : ZMod (p ^ n)) := by
  unfold unitResidue
  rw [Units.coe_map, hu]
  simp

noncomputable def evalLayer (n : ℕ) : CompletedGroupAlgebra 3 →+* Layer 3 n :=
  (Pi.evalRingHom (fun n => Layer 3 n) n).comp (compatibleFamilies 3).subtype

lemma evalLayer_sigma (n : ℕ) (u : (PadicInt 3)ˣ) :
    evalLayer n (sigma 3 u) = MonoidAlgebra.single (unitResidue 3 n u) 1 := rfl

lemma not_unit_B (u : (PadicInt 3)ˣ) : ¬ IsUnit (1 - sigma 3 u) := by
  intro h
  let φ₁ : Layer 3 1 →+* PadicInt 3 :=
    MonoidAlgebra.liftNCRingHom (RingHom.id (PadicInt 3)) (1 : (ZMod (3 ^ 1))ˣ →* PadicInt 3)
      (fun _ _ => Commute.all _ _)
  have h2 := h.map (φ₁.comp (evalLayer 1))
  have h0 : φ₁ (evalLayer 1 (1 - sigma 3 u)) = 0 := by
    simp only [map_sub, map_one, evalLayer_sigma]
    simp [φ₁, MonoidAlgebra.liftNCRingHom_single]
  rw [RingHom.comp_apply, h0] at h2
  exact not_isUnit_zero h2

lemma not_unit_C (u : (PadicInt 3)ˣ) (hu : (u : PadicInt 3) = ((2 : ℕ) : PadicInt 3)) :
    ¬ IsUnit (((2 : ℕ) : CompletedGroupAlgebra 3) - sigma 3 u) := by
  intro h
  let χ : (ZMod (3 ^ 1))ˣ →* ZMod 3 :=
    ((ZMod.castHom (dvd_pow_self 3 one_ne_zero) (ZMod 3)).toMonoidHom).comp (Units.coeHom (ZMod (3 ^ 1)))
  let φ₂ : Layer 3 1 →+* ZMod 3 :=
    MonoidAlgebra.liftNCRingHom (PadicInt.toZMod : PadicInt 3 →+* ZMod 3) χ
      (fun _ _ => Commute.all _ _)
  have h2 := h.map (φ₂.comp (evalLayer 1))
  have h0 : φ₂ (evalLayer 1 (((2 : ℕ) : CompletedGroupAlgebra 3) - sigma 3 u)) = 0 := by
    rw [map_sub, map_sub, map_natCast, evalLayer_sigma, map_natCast]
    have hv := val_residue 3 1 u 2 hu
    simp [φ₂, χ, MonoidAlgebra.liftNCRingHom_single, hv]
  rw [RingHom.comp_apply, h0] at h2
  exact not_isUnit_zero h2

end OMA.Aux_mo_330037

open OMA.Aux_mo_330037 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330037.main) := by
  intro H
  have h2 : IsUnit ((2 : ℕ) : PadicInt 3) := by
    by_contra h
    rw [PadicInt.not_isUnit_iff, PadicInt.norm_natCast_lt_one_iff] at h
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hu : ((h2.unit : (PadicInt 3)ˣ) : PadicInt 3) = ((2 : ℕ) : PadicInt 3) := IsUnit.unit_spec h2
  have hgen : ∀ n : ℕ, 0 < n → Subgroup.zpowers (OMA.S_mo_330037.unitResidue 3 n h2.unit) = ⊤ := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact gen k _ (val_residue 3 (k + 1) h2.unit 2 hu)
  rcases H 3 2 h2.unit hu hgen with h | h
  · exact not_unit_C _ hu h
  · exact not_unit_B _ h
