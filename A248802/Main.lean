import A248802.Table

/-!
# Wu's conjectures on OEIS A248802

Conjectures 1, 2, 3, 4 and 7 of Chai Wah Wu are proved; Conjectures 5 and 6 are refuted,
and the corrected forms of Conjectures 5 and 6 are proved.
-/

namespace A248802

theorem F_not_two_dvd (k : ℕ) : ¬ 2 ∣ F k := by
  intro h
  have h2 : 2 ∣ 2 ^ (2 ^ k + 2) := dvd_pow_self 2 (by positivity)
  have : 2 ∣ 3 := (Nat.dvd_add_right h2).mp h
  omega

theorem F_gt_one (k : ℕ) : 1 < F k := by
  unfold F; have := Nat.one_le_two_pow (n := 2 ^ k + 2); omega

/-- The assembly lemma: `a k = q` once `q` divides `F k` and no modulus of `Zs`
below `q` does. -/
theorem a_eq_of {k q : ℕ} (hk : 12 ≤ k) (hq : Odd q) (hq3 : 3 ≤ q) (hq' : q ≤ 2401)
    (hdiv : (k - 12) % (row q).2.1 ∈ (row q).2.2)
    (hno : ∀ m ∈ Zs, m < q → (k - 12) % (row m).2.1 ∉ (row m).2.2) : a k = q := by
  have hqd : q ∣ F k := (row_sound hq hq3 hq' k hk).2 hdiv
  have hF1 : F k ≠ 1 := (F_gt_one k).ne'
  apply le_antisymm (Nat.minFac_le_of_dvd (by omega) hqd)
  by_contra hlt
  push Not at hlt
  have hp := Nat.minFac_prime hF1
  have hpd : (F k).minFac ∣ F k := Nat.minFac_dvd _
  have hodd : Odd (F k).minFac := by
    rcases hp.eq_two_or_odd' with h2 | h2
    · exact absurd (h2 ▸ hpd) (F_not_two_dvd k)
    · exact h2
  have h3 : 3 ≤ (F k).minFac := by
    have := hp.two_le
    rcases hodd with ⟨t, ht⟩; omega
  have hmem := (row_sound hodd h3 (by omega) k hk).1 hpd
  have hZ := row_zero hodd h3 (by omega) (List.ne_nil_of_mem hmem)
  exact hno _ hZ hlt hmem

macro "zs_tac" : tactic => `(tactic| (
  intro m hm hlt
  simp only [Zs, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst_vars
  all_goals first
    | omega
    | (simp only [row_13, row_19, row_67, row_79, row_169, row_199, row_247, row_271, row_463, row_487, row_499, row_523, row_643, row_709, row_823, row_829, row_1027, row_1039, row_1237, row_1279, row_1399, row_1621, row_1669, row_1759, row_2197, row_2203, row_2251, row_2383, List.mem_cons, List.not_mem_nil, or_false] <;> omega)))

macro "div_tac" : tactic => `(tactic| (
  simp only [row_13, row_19, row_67, row_79, row_169, row_199, row_247, row_271, row_463, row_487, row_499, row_523, row_643, row_709, row_823, row_829, row_1027, row_1039, row_1237, row_1279, row_1399, row_1621, row_1669, row_1759, row_2197, row_2203, row_2251, row_2383, List.mem_cons, List.not_mem_nil, or_false] <;> omega))

/-! ### Small indices, computed directly -/

theorem a_two : a 2 = 67 := by unfold a F; norm_num
theorem a_six : a 6 = 1669 := by unfold a F; norm_num
set_option exponentiation.threshold 2000 in
theorem a_ten : a 10 = 2383 := by unfold a F; norm_num

/-! ### Conjecture 1 (first proved by AlphaProof Nexus): `a(10n+2) = 67`. -/

theorem conjecture1 (n : ℕ) : a (10 * n + 2) = 67 := by
  rcases n with _ | n
  · exact a_two
  apply a_eq_of (by omega) (by decide) (by norm_num) (by norm_num)
  · div_tac
  · zs_tac

/-! ### Conjecture 2: `a(36n+16) = 271` for `n ≢ 1 (mod 5)`. -/

theorem conjecture2 (n : ℕ) (hn : n % 5 ≠ 1) : a (36 * n + 16) = 271 := by
  apply a_eq_of (by omega) (by decide) (by norm_num) (by norm_num)
  · div_tac
  · zs_tac

/-! ### Conjecture 3: `a(84n+22) = 523` for `n ≢ 0 (mod 5)`. -/

theorem conjecture3 (n : ℕ) (hn : n % 5 ≠ 0) : a (84 * n + 22) = 523 := by
  apply a_eq_of (by omega) (by decide) (by norm_num) (by norm_num)
  · div_tac
  · zs_tac

/-! ### Conjecture 4 (first proved by AlphaProof Nexus): `a(58n+26) = 1399` off the
families of Conjectures 1-3. -/

theorem conjecture4 (n : ℕ) (h1 : n % 5 ≠ 2) (h2 : n % 18 ≠ 11) (h3 : n % 42 ≠ 26) :
    a (58 * n + 26) = 1399 := by
  apply a_eq_of (by omega) (by decide) (by norm_num) (by norm_num)
  · div_tac
  · zs_tac

/-- Wu's wording of Conjecture 4: `58n+26` is not of the form `10m+2`, nor `36m+16` with
`m ≢ 1 (mod 5)`, nor `84m+22` with `m ≢ 0 (mod 5)`. -/
theorem conjecture4_wu (n : ℕ)
    (c1 : ¬ ∃ m, 58 * n + 26 = 10 * m + 2)
    (c2 : ¬ ∃ m, 58 * n + 26 = 36 * m + 16 ∧ m % 5 ≠ 1)
    (c3 : ¬ ∃ m, 58 * n + 26 = 84 * m + 22 ∧ m % 5 ≠ 0) :
    a (58 * n + 26) = 1399 := by
  apply conjecture4
  · intro h; exact c1 ⟨(58 * n + 24) / 10, by omega⟩
  · intro h
    by_cases hm : ((58 * n + 10) / 36) % 5 = 1
    · exact c1 ⟨(58 * n + 24) / 10, by omega⟩
    · exact c2 ⟨(58 * n + 10) / 36, by omega, hm⟩
  · intro h
    by_cases hm : ((58 * n + 4) / 84) % 5 = 0
    · exact c1 ⟨(58 * n + 24) / 10, by omega⟩
    · exact c3 ⟨(58 * n + 4) / 84, by omega, hm⟩

/-! ### Conjecture 5 is false. -/

/-- `7044 = 138·51 + 6` with `51 ≢ 2 (mod 5)`, but the least prime factor is `1399`. -/
theorem a_7044 : a 7044 = 1399 := by
  have := conjecture4 121 (by norm_num) (by norm_num) (by norm_num)
  rwa [show 58 * 121 + 26 = 7044 by norm_num] at this

theorem conjecture5_false : ¬ ∀ n : ℕ, n % 5 ≠ 2 → a (138 * n + 6) = 1669 := by
  intro h
  have := h 51 (by norm_num)
  rw [show 138 * 51 + 6 = 7044 by norm_num, a_7044] at this
  norm_num at this

/-- Corrected Conjecture 5: `a(138n+6) = 1669` iff `n ≢ 2 (mod 5)` and `n ≢ 22 (mod 29)`. -/
theorem conjecture5_corrected (n : ℕ) (h1 : n % 5 ≠ 2) (h2 : n % 29 ≠ 22) :
    a (138 * n + 6) = 1669 := by
  rcases n with _ | n
  · exact a_six
  apply a_eq_of (by omega) (by decide) (by norm_num) (by norm_num)
  · div_tac
  · zs_tac

/-! ### Conjecture 6 is false. -/

/-- The class of `1759`: `1759 ∣ F k` exactly for `k ≡ 274 (mod 292)`. -/
theorem class1759 (n : ℕ) (h1 : n % 5 ≠ 4) (h2 : n % 21 ≠ 0) (h3 : n % 29 ≠ 21)
    (h4 : n % 69 ≠ 35) : a (292 * n + 274) = 1759 := by
  apply a_eq_of (by omega) (by decide) (by norm_num) (by norm_num)
  · div_tac
  · zs_tac

theorem a_3486 : a 3486 = 1759 := by
  have := class1759 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [show 292 * 11 + 274 = 3486 by norm_num] at this

/-- A direct certificate: `2203 ∣ F 5950` and no listed modulus below `2203` divides it. -/
theorem a_5950 : a 5950 = 2203 :=
  a_eq_of (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide +kernel)
    (by decide +kernel)

/-- `3486 = 44·79 + 10` lies in none of the families of Conjectures 1-5, yet
`a(3486) = 1759 ≠ 2383`. -/
theorem conjecture6_false :
    (¬ ∃ m, 3486 = 10 * m + 2) ∧ (¬ ∃ m, 3486 = 36 * m + 16) ∧
    (¬ ∃ m, 3486 = 84 * m + 22) ∧ (¬ ∃ m, 3486 = 58 * m + 26) ∧
    (¬ ∃ m, 3486 = 138 * m + 6) ∧ 3486 = 44 * 79 + 10 ∧ a 3486 ≠ 2383 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num, by rw [a_3486]; norm_num⟩ <;>
    rintro ⟨m, hm⟩ <;> omega

/-- Corrected Conjecture 6. -/
theorem conjecture6_corrected (n : ℕ) (h1 : n % 5 ≠ 3) (h2 : n % 21 ≠ 6) (h3 : n % 29 ≠ 3)
    (h4 : n % 69 ≠ 25) (h5 : n % 73 ≠ 6) (h6 : n % 183 ≠ 135) :
    a (44 * n + 10) = 2383 := by
  rcases n with _ | n
  · exact a_ten
  apply a_eq_of (by omega) (by decide) (by norm_num) (by norm_num)
  · div_tac
  · zs_tac

/-! ### Conjecture 7: `a(300n+68) = 2251` for `n ≢ 19 (mod 29)`. -/

theorem conjecture7 (n : ℕ) (hn : n % 29 ≠ 19) : a (300 * n + 68) = 2251 := by
  apply a_eq_of (by omega) (by decide) (by norm_num) (by norm_num)
  · div_tac
  · zs_tac

end A248802
