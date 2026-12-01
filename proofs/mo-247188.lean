import OMAStatements.S_mo_247188
import Mathlib

namespace OMA.Aux_mo247188

abbrev N : Type := DirectSum ℕ (fun i => ZMod (2 ^ i))

instance instOpMod : Module ℤᵐᵒᵖ N :=
  Module.compHom N ((RingHom.id ℤ).fromOpposite (fun _ _ => Commute.all _ _))

instance instCS : IsCentralScalar ℤ N := ⟨fun r m => rfl⟩

abbrev RR : Type := TrivSqZeroExt ℤ N

lemma exists_pow_smul (m : N) : ∃ n : ℕ, ((2 : ℤ) ^ n) • m = 0 := by
  induction m using DirectSum.induction_on with
  | zero => exact ⟨0, by simp⟩
  | of i x =>
    refine ⟨i, ?_⟩
    rw [← map_zsmul (DirectSum.of (fun i => ZMod (2 ^ i)) i)]
    have : ((2 : ℤ) ^ i) • x = 0 := by
      have h0 : ((2 : ZMod (2 ^ i)) ^ i) = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ i)
      rw [zsmul_eq_mul]; push_cast; rw [h0, zero_mul]
    rw [this]; simp
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rw [smul_add, pow_add]
    simp only [mul_smul]
    rw [smul_comm ((2 : ℤ) ^ a) ((2 : ℤ) ^ b) x, ha, hb]
    simp

open OMA.S_mo_247188

lemma mul_fst (x y : RR) : (x * y).fst = x.fst * y.fst := TrivSqZeroExt.fst_mul x y

lemma mul_snd (x y : RR) : (x * y).snd = x.fst • y.snd + y.fst • x.snd := by
  rw [TrivSqZeroExt.snd_mul]
  rfl

def aI : Ideal RR := Ideal.span {(TrivSqZeroExt.inl (2 : ℤ) : RR)}

def pI : Ideal RR := RingHom.ker (TrivSqZeroExt.fstHom ℤ ℤ N).toRingHom

lemma mem_pI (x : RR) : x ∈ pI ↔ x.fst = 0 := by
  simp [pI, RingHom.mem_ker]

lemma pI_prime : pI.IsPrime := RingHom.ker_isPrime _

lemma inl_pow2 (n : ℕ) : (TrivSqZeroExt.inl (2 : ℤ) : RR) ^ n = TrivSqZeroExt.inl ((2 : ℤ) ^ n) := by
  first | exact TrivSqZeroExt.inl_pow _ _ | exact (TrivSqZeroExt.inl_pow _ _).symm

set_option maxHeartbeats 1000000 in
lemma mem_tors (x : RR) : x ∈ torsion aI RR ↔ x.fst = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    have hm : (TrivSqZeroExt.inl (2 : ℤ) : RR) ^ n ∈ aI ^ n :=
      Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n
    have h := hn _ hm
    rw [smul_eq_mul] at h
    have h2 := congrArg TrivSqZeroExt.fst h
    rw [mul_fst] at h2
    have h3 : ((TrivSqZeroExt.inl (2 : ℤ) : RR) ^ n).fst = 2 ^ n := by
      rw [inl_pow2]; simp
    rw [h3] at h2
    simpa using h2
  · intro h
    obtain ⟨n, hn⟩ := exists_pow_smul x.snd
    refine ⟨n, fun s hs => ?_⟩
    rw [aI, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hs
    obtain ⟨c, rfl⟩ := hs
    rw [smul_eq_mul, mul_right_comm]
    have : (TrivSqZeroExt.inl (2 : ℤ) : RR) ^ n * x = 0 := by
      ext
      · simp [mul_fst, inl_pow2, h]
      · rw [mul_snd]
        simp [inl_pow2, hn, h]
    rw [this, zero_mul]

lemma pI_mem_quot : pI ∈ Ass RR (RR ⧸ torsion aI RR) := by
  refine ⟨pI_prime, Submodule.Quotient.mk 1, fun r => ?_⟩
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero,
    mem_tors, mem_pI]

lemma pI_not_ass : pI ∉ Ass RR RR := by
  rintro ⟨_, x, hx⟩
  have h1 : x.fst = 0 := by
    have key : ∀ i : ℕ, ((2 : ℤ) ^ i) ∣ x.fst := by
      intro i
      have hr : (TrivSqZeroExt.inr (DirectSum.of (fun i => ZMod (2 ^ i)) i 1) : RR) ∈ pI := by
        rw [mem_pI]; simp
      have h := (hx _).1 hr
      rw [smul_eq_mul] at h
      have h2 := congrArg TrivSqZeroExt.snd h
      rw [mul_snd] at h2
      simp at h2
      have h3 := congrArg (fun y : N => y i) h2
      rw [DirectSum.smul_apply, DirectSum.of_eq_same] at h3
      have h4 : ((x.fst : ℤ) : ZMod (2 ^ i)) = 0 := by
        simpa [zsmul_eq_mul] using h3
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd x.fst (2 ^ i)).1 h4
      exact_mod_cast this
    by_contra hne
    have h5 := key x.fst.natAbs
    have h6 : x.fst.natAbs < 2 ^ x.fst.natAbs := Nat.lt_two_pow_self
    have h7 := Int.natAbs_dvd_natAbs.2 h5
    simp at h7
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hne) h7
    omega
  obtain ⟨k, hk⟩ := exists_pow_smul x.snd
  have hr : (TrivSqZeroExt.inl ((2 : ℤ) ^ k) : RR) • x = 0 := by
    rw [smul_eq_mul]
    ext
    · simp [mul_fst, h1]
    · rw [mul_snd]; simp [hk, h1]
  have := (hx _).2 hr
  rw [mem_pI] at this
  simp at this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247188.main) := by
  intro h
  have hFG : aI.FG := ⟨{(TrivSqZeroExt.inl (2 : ℤ) : RR)}, by simp [aI]⟩
  have h1 := h RR aI RR hFG
  have hp := pI_mem_quot
  rw [← h1] at hp
  exact pI_not_ass hp.1

end OMA.Aux_mo247188
