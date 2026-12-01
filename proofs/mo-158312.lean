import OMAStatements.S_mo_158312
import Mathlib

namespace OMA.Aux_mo_158312
open MvPolynomial

variable {k : Type*} [CommRing k]

noncomputable abbrev Ik (k : Type*) [CommRing k] : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) k)}

noncomputable def e (n : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 n

lemma pow_eq (n : ℕ) : (Ik k) ^ n = Ideal.span {monomial (e n) (1 : k)} := by
  rw [Ideal.span_singleton_pow, mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul,
    e, one_mul]

lemma K1 {n : ℕ} {g : MvPolynomial (Fin 2) k} (hg : g ∈ (Ik k) ^ n) (p : Fin 2 →₀ ℕ)
    (hp : p 0 < n ∨ p 1 < n) : coeff p g = 0 := by
  rw [pow_eq, Ideal.mem_span_singleton'] at hg
  obtain ⟨h, rfl⟩ := hg
  rw [mul_comm, coeff_monomial_mul']
  have : ¬ e n ≤ p := by
    intro hle
    have h0 := hle 0
    have h1 := hle 1
    simp [e] at h0 h1
    omega
  simp [this]

lemma K2 {n : ℕ} {g : MvPolynomial (Fin 2) k}
    (hg : ∀ p : Fin 2 →₀ ℕ, (p 0 < n ∨ p 1 < n) → coeff p g = 0) : g ∈ (Ik k) ^ n := by
  rw [pow_eq]
  have : Ideal.span {monomial (e n) (1 : k)} =
      Ideal.span ((fun s => monomial s (1 : k)) '' {e n}) := by
    rw [Set.image_singleton]
  rw [this, mem_ideal_span_monomial_image]
  intro xi hxi
  refine ⟨e n, rfl, ?_⟩
  rw [MvPolynomial.mem_support_iff] at hxi
  by_contra hle
  apply hxi
  apply hg
  rw [Finsupp.le_def, Fin.forall_fin_two] at hle
  simp [e] at hle
  omega

lemma lift_le (a : AdicCompletion (Ik k) (MvPolynomial (Fin 2) k)) {m n : ℕ} (hmn : m ≤ n)
    (r : MvPolynomial (Fin 2) k)
    (hr : Ideal.Quotient.mk ((Ik k) ^ n) r = AdicCompletion.evalₐ (Ik k) n a) :
    Ideal.Quotient.mk ((Ik k) ^ m) r = AdicCompletion.evalₐ (Ik k) m a := by
  induction a using AdicCompletion.induction_on with
  | _ f =>
  rw [AdicCompletion.evalₐ_mk] at hr ⊢
  have h1 : r - f.val n ∈ (Ik k) ^ n := Ideal.Quotient.eq.mp hr
  have h2 : r - f.val n ∈ (Ik k) ^ m := Ideal.pow_le_pow_right hmn h1
  have h3 := Ideal.Quotient.eq.mpr h2
  rw [h3]
  exact AdicCompletion.Ideal.mk_eq_mk (Ik k) hmn f


noncomputable def rep (a : AdicCompletion (Ik k) (MvPolynomial (Fin 2) k)) (n : ℕ) :
    MvPolynomial (Fin 2) k :=
  Function.surjInv (Ideal.Quotient.mk_surjective (I := (Ik k) ^ n))
    (AdicCompletion.evalₐ (Ik k) n a)

lemma rep_spec (a : AdicCompletion (Ik k) (MvPolynomial (Fin 2) k)) (n : ℕ) :
    Ideal.Quotient.mk ((Ik k) ^ n) (rep a n) = AdicCompletion.evalₐ (Ik k) n a :=
  Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := (Ik k) ^ n)) _

lemma L1 (a : AdicCompletion (Ik k) (MvPolynomial (Fin 2) k)) {n : ℕ}
    (r : MvPolynomial (Fin 2) k)
    (hr : Ideal.Quotient.mk ((Ik k) ^ n) r = AdicCompletion.evalₐ (Ik k) n a)
    (p : Fin 2 →₀ ℕ) (hp : p 0 < n ∨ p 1 < n) :
    coeff p r = coeff p (rep a (p 0 + 1)) := by
  have h1 := lift_le a (min_le_left n (p 0 + 1)) r hr
  have h2 := lift_le a (min_le_right n (p 0 + 1)) (rep a (p 0 + 1)) (rep_spec a _)
  have h3 : r - rep a (p 0 + 1) ∈ (Ik k) ^ (min n (p 0 + 1)) :=
    Ideal.Quotient.eq.mp (h1.trans h2.symm)
  have h4 := K1 h3 p (by omega)
  rw [coeff_sub, sub_eq_zero] at h4
  exact h4

noncomputable def Phi (a : AdicCompletion (Ik k) (MvPolynomial (Fin 2) k)) :
    MvPowerSeries (Fin 2) k :=
  fun p => coeff p (rep a (p 0 + 1))

lemma Phi_apply (a : AdicCompletion (Ik k) (MvPolynomial (Fin 2) k)) {n : ℕ}
    (r : MvPolynomial (Fin 2) k)
    (hr : Ideal.Quotient.mk ((Ik k) ^ n) r = AdicCompletion.evalₐ (Ik k) n a)
    (p : Fin 2 →₀ ℕ) (hp : p 0 < n) :
    MvPowerSeries.coeff p (Phi a) = coeff p r := by
  rw [L1 a r hr p (Or.inl hp)]
  rfl

lemma Phi_lift (a : AdicCompletion (Ik k) (MvPolynomial (Fin 2) k))
    (r : MvPolynomial (Fin 2) k) (p : Fin 2 →₀ ℕ)
    (hr : Ideal.Quotient.mk ((Ik k) ^ (p 0 + 1)) r = AdicCompletion.evalₐ (Ik k) (p 0 + 1) a) :
    MvPowerSeries.coeff p (Phi a) = coeff p r :=
  Phi_apply a r hr p (by omega)

noncomputable def PhiHom :
    AdicCompletion (Ik k) (MvPolynomial (Fin 2) k) →+* MvPowerSeries (Fin 2) k where
  toFun := Phi
  map_one' := by
    ext p
    rw [Phi_lift 1 1 p (by simp)]
    simp [MvPolynomial.coeff_one, MvPowerSeries.coeff_one, eq_comm]
  map_zero' := by
    ext p
    rw [Phi_lift 0 0 p (by simp)]
    simp
  map_add' a b := by
    ext p
    rw [Phi_lift (a + b) (rep a (p 0 + 1) + rep b (p 0 + 1)) p
      (by rw [map_add, map_add, rep_spec, rep_spec]),
      map_add (MvPowerSeries.coeff p), Phi_lift a _ p (rep_spec a _),
      Phi_lift b _ p (rep_spec b _)]
    simp
  map_mul' a b := by
    classical
    ext p
    rw [Phi_lift (a * b) (rep a (p 0 + 1) * rep b (p 0 + 1)) p
      (by rw [map_mul, map_mul, rep_spec, rep_spec]), MvPolynomial.coeff_mul,
      MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h0 : x.1 0 + x.2 0 = p 0 := by rw [← hx]; rfl
    rw [Phi_apply a (n := p 0 + 1) _ (rep_spec a _) x.1 (by omega),
      Phi_apply b (n := p 0 + 1) _ (rep_spec b _) x.2 (by omega)]

lemma PhiHom_injective :
    Function.Injective (PhiHom (k := k)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [map_zero, ← rep_spec a n, Ideal.Quotient.eq_zero_iff_mem]
  apply K2
  intro p hp
  rw [L1 a _ (rep_spec a n) p hp]
  have : MvPowerSeries.coeff p (PhiHom a) = 0 := by rw [ha]; simp
  exact this

end OMA.Aux_mo_158312

theorem OMA.solution : type_of% @OMA.S_mo_158312.main := by
  intro k _ _
  have : IsDomain (MvPowerSeries (Fin 2) k) := NoZeroDivisors.to_isDomain _
  exact (OMA.Aux_mo_158312.PhiHom_injective (k := k)).isDomain _
