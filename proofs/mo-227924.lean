import OMAStatements.S_mo_227924
import Mathlib

namespace OMA.Aux_mo_227924
open OMA.S_mo_227924

lemma kl_zero (p : ℕ) [Fact p.Prime] :
    Kl p 0 0 Finset.univ = ((p - 1 : ℕ) : ℂ) := by
  have h0 : ∀ q : (ZMod p)ˣ, e p (((q : ZMod p)) * ((0:ℤ) : ZMod p) + ((0:ℤ) : ZMod p) * ((q⁻¹ : (ZMod p)ˣ) : ZMod p)) = 1 := by
    intro q
    rw [Int.cast_zero, mul_zero, zero_mul, add_zero]
    unfold e
    rw [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero]
  unfold Kl
  rw [Finset.sum_congr rfl (fun q _ => h0 q)]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  simp

end OMA.Aux_mo_227924

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227924.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (Nat.ceil ((|C| + 2) ^ 2) + 1)
  haveI : Fact p.Prime := ⟨hp2⟩
  have h := hC p hp2.one_le 0 0 Finset.univ
    ⟨0, fun q _ hq => ⟨-q, Finset.mem_univ _, by simp⟩⟩
    (by
      rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp2]
      have hp0 : (4:ℝ) ≤ p := by
        have h1 : (4:ℝ) ≤ ((Nat.ceil ((|C| + 2) ^ 2) : ℕ) : ℝ) := by
          refine le_trans ?_ (Nat.le_ceil _)
          nlinarith [abs_nonneg C]
        have h2 : ((Nat.ceil ((|C| + 2) ^ 2) + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp1
        push_cast at h2; linarith
      have : Real.sqrt p ≤ p - 1 := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      rw [Nat.cast_sub hp2.one_le]; simpa using this)
  rw [OMA.Aux_mo_227924.kl_zero] at h
  have hp0 : (4:ℝ) ≤ p := by
    have h1 : (4:ℝ) ≤ ((Nat.ceil ((|C| + 2) ^ 2) : ℕ) : ℝ) := by
      refine le_trans ?_ (Nat.le_ceil _)
      nlinarith [abs_nonneg C]
    have h2 : ((Nat.ceil ((|C| + 2) ^ 2) + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp1
    push_cast at h2; linarith
  have hge : (|C| + 2) ^ 2 ≤ (p:ℝ) := by
    have h1 := Nat.le_ceil ((|C| + 2) ^ 2)
    have h2 : ((Nat.ceil ((|C| + 2) ^ 2) + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp1
    push_cast at h2; linarith
  have hs : |C| + 2 ≤ Real.sqrt p := by
    apply Real.le_sqrt_of_sq_le hge
  have hs2 : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (by linarith)
  have hcast : ((p - 1 : ℕ) : ℝ) = (p:ℝ) - 1 := by
    rw [Nat.cast_sub hp2.one_le]; simp
  rw [show (((p - 1 : ℕ) : ℂ)) = (((p - 1 : ℕ) : ℝ) : ℂ) by simp, Complex.norm_real, hcast,
    Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h
  nlinarith [le_abs_self C, abs_nonneg C, Real.sqrt_nonneg (p:ℝ)]
