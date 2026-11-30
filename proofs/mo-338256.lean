import OMAStatements.S_mo_338256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_338256.main := by
  intro m n hn
  constructor
  · intro h
    have : NeZero n := ⟨hn.ne'⟩
    have := h (Multiplicative (ZMod n)) (by simp) (Multiplicative.ofAdd 1)
    have h2 : (m : ZMod n) = 0 := by
      have := congrArg Multiplicative.toAdd this
      simpa using this
    exact (ZMod.natCast_eq_zero_iff m n).mp h2
  · intro h G _ _ hc g
    obtain ⟨k, rfl⟩ := h
    rw [pow_mul, ← hc, pow_card_eq_one, one_pow]
