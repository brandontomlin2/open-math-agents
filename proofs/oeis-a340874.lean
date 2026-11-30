import OMAStatements.S_oeis_a340874

namespace OMA.Aux_a340874

def Hset : Finset ℕ := {0, 4, 10, 22, 24, 30, 34, 36, 42, 46, 64, 66, 106, 226}

lemma adm : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ Hset, h % p ≠ r := by
  intro p hp
  by_cases h17 : p < 17
  · interval_cases p <;> first
      | (exfalso; revert hp; norm_num; done)
      | exact ⟨1, by norm_num, by decide⟩
      | exact ⟨2, by norm_num, by decide⟩
      | exact ⟨3, by norm_num, by decide⟩
      | exact ⟨5, by norm_num, by decide⟩
      | exact ⟨6, by norm_num, by decide⟩
  · have h17 := not_lt.mp h17
    have hc : (Hset.image (· % p)).card < (Finset.range p).card := by
      calc (Hset.image (· % p)).card ≤ Hset.card := Finset.card_image_le
        _ = 14 := by decide
        _ < p := by omega
        _ = _ := (Finset.card_range p).symm
    obtain ⟨r, hr, hr2⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    refine ⟨r, Finset.mem_range.mp hr, fun h hh he => hr2 ?_⟩
    exact Finset.mem_image.mpr ⟨h, hh, he⟩

lemma nd {n p : ℕ} (hn : n.Prime) (hp : 1 < p) (hlt : p < n) : n % p ≠ 0 := fun h => by
  have := (Nat.Prime.eq_one_or_self_of_dvd hn p (Nat.dvd_of_mod_eq_zero h))
  omega

lemma facts (x : ℕ) (hx : 100 < x) (hH : ∀ h ∈ Hset, (x + h).Prime) (p : ℕ) (hp : 1 < p)
    (hp2 : p ≤ 13) : ∀ h ∈ Hset, (x + h) % p ≠ 0 :=
  fun h hh => nd (hH h hh) hp (by
    have : h ∈ Hset := hh
    omega)

lemma notp {n p : ℕ} (hp : 1 < p) (hlt : p < n) (h : n % p = 0) :
    ¬ n.Prime := fun hn => nd hn hp hlt h

lemma notp2 {x d p : ℕ} (hx : 100 < x) (hp : 1 < p) (hp13 : p ≤ 13) (h : (x + d) % p = 0) :
    ¬ (x + d).Prime := notp hp (by omega) h

lemma gen {x d p r : ℕ} (h : x % p = r) (hd : (r + d) % p = 0) : (x + d) % p = 0 := by
  rw [Nat.add_mod, h, Nat.add_mod_mod]; exact hd

lemma resid {x p c : ℕ} (hp : 0 < p) (key : ∀ r < p, (∀ h ∈ Hset, (r + h) % p ≠ 0) → r = c)
    (f : ∀ h ∈ Hset, (x + h) % p ≠ 0) : x % p = c :=
  key _ (Nat.mod_lt _ hp) (fun h hh => by rw [Nat.mod_add_mod]; exact f h hh)

lemma nonprime (x : ℕ) (hx : 100 < x) (hH : ∀ h ∈ Hset, (x + h).Prime) :
    ∀ d, 0 < d → d < 42 → d ≠ 4 → d ≠ 10 → d ≠ 22 → d ≠ 24 → d ≠ 30 → d ≠ 34 → d ≠ 36 →
      ¬ (x + d).Prime := by
  have h2 : x % 2 = 1 := resid (by norm_num) (by decide +kernel) (facts x hx hH 2 (by norm_num) (by norm_num))
  have h3 : x % 3 = 1 := resid (by norm_num) (by decide +kernel) (facts x hx hH 3 (by norm_num) (by norm_num))
  have h5 : x % 5 = 2 := resid (by norm_num) (by decide +kernel) (facts x hx hH 5 (by norm_num) (by norm_num))
  have h7 : x % 7 = 2 := resid (by norm_num) (by decide +kernel) (facts x hx hH 7 (by norm_num) (by norm_num))
  have h11 : x % 11 = 6 := resid (by norm_num) (by decide +kernel) (facts x hx hH 11 (by norm_num) (by norm_num))
  have h13 : x % 13 = 7 := resid (by norm_num) (by decide +kernel) (facts x hx hH 13 (by norm_num) (by norm_num))
  intro d h0 h42 a b c e f g i
  have hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 23 ∨ d = 25 ∨ d = 26 ∨ d = 27 ∨ d = 28 ∨ d = 29 ∨ d = 31 ∨ d = 32 ∨ d = 33 ∨ d = 35 ∨ d = 37 ∨ d = 38 ∨ d = 39 ∨ d = 40 ∨ d = 41 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h3 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h13 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h3 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h7 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h3 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h11 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h5 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h3 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h3 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h5 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h3 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h3 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h7 (by norm_num))
  · exact notp2 hx (by norm_num) (by norm_num) (gen h2 (by norm_num))

lemma count_const {a : ℕ} : ∀ b, a + 1 ≤ b → (∀ c, a < c → c < b → ¬ c.Prime) →
    Nat.count Nat.Prime b = Nat.count Nat.Prime (a + 1) := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => intro _; rfl
  | succ b hb ih =>
    intro h
    rw [Nat.count_succ, ih (fun c h1 h2 => h c h1 (by omega))]
    have : ¬ b.Prime := h b (by omega) (by omega)
    simp [this]

lemma succ_count (x a b : ℕ) (ha : (x + a).Prime) (hb : (x + b).Prime) (hab : a < b)
    (hno : ∀ d, a < d → d < b → ¬ (x + d).Prime) :
    Nat.count Nat.Prime (x + b) = Nat.count Nat.Prime (x + a) + 1 := by
  have h1 := count_const (a := x + a) (x + b) (by omega) (fun c h1 h2 => by
    have := hno (c - x) (by omega) (by omega)
    rwa [show x + (c - x) = c by omega] at this)
  rw [h1, Nat.count_succ]
  simp [ha]

lemma main_aux (x : ℕ) (hx : 100 < x) (hH : ∀ h ∈ Hset, (x + h).Prime) :
    OMA.S_oeis_a340874.primeMatrix (Nat.count Nat.Prime x + 1) = OMA.S_oeis_a340874.pattern x := by
  have hnp := nonprime x hx hH
  have hp : ∀ h, h ∈ [0, 4, 10, 22, 24, 30, 34, 36, 42] → (x + h).Prime := fun h hh => by
    apply hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    simp only [Hset, Finset.mem_insert, Finset.mem_singleton]
    omega
  have p0 := hp 0 (by simp)
  have p4 := hp 4 (by simp)
  have p10 := hp 10 (by simp)
  have p22 := hp 22 (by simp)
  have p24 := hp 24 (by simp)
  have p30 := hp 30 (by simp)
  have p34 := hp 34 (by simp)
  have p36 := hp 36 (by simp)
  have p42 := hp 42 (by simp)
  have c4 := succ_count x 0 4 p0 p4 (by norm_num) (fun d h1 h2 => hnp d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have c10 := succ_count x 4 10 p4 p10 (by norm_num) (fun d h1 h2 => hnp d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have c22 := succ_count x 10 22 p10 p22 (by norm_num) (fun d h1 h2 => hnp d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have c24 := succ_count x 22 24 p22 p24 (by norm_num) (fun d h1 h2 => hnp d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have c30 := succ_count x 24 30 p24 p30 (by norm_num) (fun d h1 h2 => hnp d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have c34 := succ_count x 30 34 p30 p34 (by norm_num) (fun d h1 h2 => hnp d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have c36 := succ_count x 34 36 p34 p36 (by norm_num) (fun d h1 h2 => hnp d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have c42 := succ_count x 36 42 p36 p42 (by norm_num) (fun d h1 h2 => hnp d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have e : ∀ h, (x + h).Prime → Nat.nth Nat.Prime (Nat.count Nat.Prime (x + h)) = x + h :=
    fun h ph => Nat.nth_count ph
  have e4 := e 4 p4
  have e10 := e 10 p10
  have e22 := e 22 p22
  have e24 := e 24 p24
  have e30 := e 30 p30
  have e34 := e 34 p34
  have e36 := e 36 p36
  have e42 := e 42 p42
  rw [c42, c36, c34, c30, c24, c22, c10, c4] at e42
  rw [c36, c34, c30, c24, c22, c10, c4] at e36
  rw [c34, c30, c24, c22, c10, c4] at e34
  rw [c30, c24, c22, c10, c4] at e30
  rw [c24, c22, c10, c4] at e24
  rw [c22, c10, c4] at e22
  rw [c10, c4] at e10
  rw [c4] at e4
  have e0 : Nat.nth Nat.Prime (Nat.count Nat.Prime x) = x := by simpa using e 0 p0
  generalize Nat.count Nat.Prime x = n at e0 e4 e10 e22 e24 e30 e34 e36 e42 ⊢
  have f1 : Nat.nth Nat.Prime (n + 1) = x + 4 := by simpa using e4
  have f2 : Nat.nth Nat.Prime (n + 2) = x + 10 := e10
  have f3 : Nat.nth Nat.Prime (n + 3) = x + 22 := e22
  have f4 : Nat.nth Nat.Prime (n + 4) = x + 24 := e24
  have f5 : Nat.nth Nat.Prime (n + 5) = x + 30 := e30
  have f6 : Nat.nth Nat.Prime (n + 6) = x + 34 := e34
  have f7 : Nat.nth Nat.Prime (n + 7) = x + 36 := e36
  have f8 : Nat.nth Nat.Prime (n + 8) = x + 42 := e42
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_oeis_a340874.primeMatrix, OMA.S_oeis_a340874.pattern, e0, f1, f2, f3, f4, f5, f6, f7, f8]

end OMA.Aux_a340874

theorem OMA.solution : type_of% @OMA.S_oeis_a340874.main := by
  refine ⟨fun hpt => ?_, fun k x hk h => ?_⟩
  · apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨x, hxB, hxH⟩ := hpt OMA.Aux_a340874.Hset OMA.Aux_a340874.adm
      (max (Nat.nth Nat.Prime N) 100)
    have hx100 : 100 < x := lt_of_le_of_lt (le_max_right _ _) hxB
    have hxN : Nat.nth Nat.Prime N < x := lt_of_le_of_lt (le_max_left _ _) hxB
    refine ⟨Nat.count Nat.Prime x + 1, ⟨by omega, x, OMA.Aux_a340874.main_aux x hx100 hxH⟩, ?_⟩
    have hp : (Nat.nth Nat.Prime N).Prime := Nat.prime_nth_prime N
    have hm := Nat.count_monotone Nat.Prime (show Nat.nth Nat.Prime N + 1 ≤ x by omega)
    rw [Nat.count_succ, Nat.count_nth_of_infinite Nat.infinite_setOf_prime N] at hm
    simp [hp] at hm
    omega
  · rw [h]
    simp [OMA.S_oeis_a340874.pattern, Matrix.det_fin_three]
    ring
