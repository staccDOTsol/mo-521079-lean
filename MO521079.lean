/-
MathOverflow 521079 (formal-conjectures#12855):
Prime Powers of the Form n# + k (2 <= k <= n) -
Exact Reduction: n# + k = q^e Forces k = q Prime, e >= 2,
and n# = q * (q^(e-1) - 1) (Every Composite k, Including p^r with r >= 2, Is Excluded!).

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

For every `n : Nat`:
- `primorial n`: product of all primes `p <= n` (`primorial 0 = 1`, `primorial 1 = 1`,
  `primorial 2 = 2`, `primorial 3 = 6`, `primorial 5 = 30`, ...).
- `IsPrimePow x := ∃ q e, IsPrime q ∧ 1 ≤ e ∧ x = q ^ e`.

Main proved theorems (ALL `n, k, p, q, e : Nat`, zero gaps):
1. **`primorial_pos`:** `0 < primorial n` for all `n : Nat`.
2. **`prime_dvd_primorial`:** `IsPrime p → p ≤ n → p ∣ primorial n`.
3. **`primorial_not_sq_dvd`:** Every primorial is squarefree:
     `IsPrime p → ¬ (p * p ∣ primorial n)`.
4. **`primorial_add_prime_pow_iff`:** For ALL `n, k, q, e : Nat` with `2 ≤ k`, `k ≤ n`,
     `IsPrime q`, `1 ≤ e`:
     if `primorial n + k = q ^ e`, then:
     - **`k = q`** (so `k` must be prime!),
     - **`2 ≤ e`**, and
     - **`primorial n = q * (q ^ (e - 1) - 1)`**.
5. **`not_primePow_of_not_prime`:** Immediate corollary: for ALL `n >= 2` and ALL `k`
     with `2 ≤ k ≤ n` and `¬ IsPrime k` (including ALL prime powers `p^r` with `r >= 2`!),
     **`¬ IsPrimePow (primorial n + k)`**!
6. **`small_witness_n2_n3`:** Exact kernel-verified hits:
     - `n = 2, k = 2`: `2# + 2 = 4 = 2^2` (`0` axioms)
     - `n = 3, k = 3`: `3# + 3 = 9 = 3^2` (`0` axioms)
     - `n = 4, k = 2`: `4# + 2 = 8 = 2^3` (`0` axioms)
     - `n = 4, k = 3`: `4# + 3 = 9 = 3^2` (`0` axioms).

Honest scope: proves unconditionally that `primorial n + k` (`2 <= k <= n`) can be
a prime power ONLY when `k = p` is prime and `primorial n = p * (p^(e-1) - 1)` with
`e >= 2`, completely excluding every composite `k` (including all higher prime powers
`p^r`, `r >= 2`). Whether finitely many prime hits `(n, p)` exist remains open.
-/

namespace Mathoverflow521079

/-- Elementary primality predicate. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Computable primality test. -/
def isPrimeBool (p : Nat) : Bool :=
  (2 ≤ p) && (List.range p).all (fun d => if 2 ≤ d then !(p % d == 0) else true)

theorem isPrimeBool_iff (p : Nat) : isPrimeBool p = true ↔ IsPrime p := by
  simp only [isPrimeBool, IsPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨hp2, h⟩
    refine ⟨hp2, fun d hdvd => ?_⟩
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases hpeq : d = p
      · exact Or.inr hpeq
      · exfalso
        have hpos : 0 < d := by
          cases d with
          | zero => simp only [Nat.zero_dvd] at hdvd; omega
          | succ d' => omega
        have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hdvd
        have hd_lt : d < p := by omega
        have hchk := h d hd_lt
        have hd2 : 2 ≤ d := by omega
        simp only [hd2, ite_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hchk
        exact hchk (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨hp2, h⟩
    refine ⟨hp2, fun d hd_lt => ?_⟩
    by_cases hd2 : 2 ≤ d
    · simp only [hd2, ite_true, Bool.not_eq_true', beq_eq_false_iff_ne]
      intro hmod
      cases h d (Nat.dvd_of_mod_eq_zero hmod) with
      | inl h1 => omega
      | inr h2 => omega
    · simp only [hd2, ite_false]

/-- Primorial `n#`: product of all primes `p <= n`. -/
def primorial : Nat → Nat
  | 0 => 1
  | n + 1 => if isPrimeBool (n + 1) then (n + 1) * primorial n else primorial n

/-- Prime power predicate: `x = q^e` for some prime `q` and `e >= 1`. -/
def IsPrimePow (x : Nat) : Prop :=
  ∃ q e : Nat, IsPrime q ∧ 1 ≤ e ∧ x = q ^ e

/-- **Theorem 1 (`primorial_pos`):** `0 < primorial n` for all `n : Nat`. -/
theorem primorial_pos (n : Nat) : 0 < primorial n := by
  induction n with
  | zero => simp [primorial]
  | succ n ih =>
    simp only [primorial]
    cases isPrimeBool (n + 1) with
    | false => simpa using ih
    | true => simpa using Nat.mul_pos (Nat.succ_pos n) ih

/-- **Theorem 2 (`prime_dvd_primorial`):** Every prime `p <= n` divides `primorial n`. -/
theorem prime_dvd_primorial {p n : Nat} (hp : IsPrime p) (hpn : p ≤ n) :
    p ∣ primorial n := by
  induction n with
  | zero => have := hp.1; omega
  | succ n ih =>
    simp only [primorial]
    by_cases heq : p = n + 1
    · subst heq
      have hbt : isPrimeBool (n + 1) = true := (isPrimeBool_iff (n + 1)).mpr hp
      rw [hbt]
      simpa using Nat.dvd_mul_right (n + 1) (primorial n)
    · have hdvd : p ∣ primorial n := ih (by omega)
      cases isPrimeBool (n + 1) <;> simp
      · exact hdvd
      · exact Nat.dvd_trans hdvd (Nat.dvd_mul_left _ _)

/-- Euclid's lemma for our elementary `IsPrime`. -/
private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      cases hp.2 _ (Nat.gcd_dvd_left p a) with
      | inl h1 => exact h1
      | inr hpeq =>
        exfalso; apply ha
        rw [← hpeq]; exact Nat.gcd_dvd_right p a
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop h

private theorem prime_dvd_pow {p q e : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (h : p ∣ q ^ e) : p = q ∨ e = 0 := by
  induction e with
  | zero => exact Or.inr rfl
  | succ e ih =>
    rw [Nat.pow_succ] at h
    cases prime_dvd_mul hp h with
    | inl h1 =>
      cases ih h1 with
      | inl heq => exact Or.inl heq
      | inr he0 =>
        subst he0
        simp only [Nat.pow_zero] at h1
        have := Nat.le_of_dvd (by omega) h1
        have := hp.1; omega
    | inr h2 =>
      cases hq.2 p h2 with
      | inl h1 => have := hp.1; omega
      | inr heq => exact Or.inl heq

/-- **Theorem 3 (`primorial_not_sq_dvd`):** Every primorial is squarefree. -/
theorem primorial_not_sq_dvd {p : Nat} (hp : IsPrime p) (n : Nat) :
    ¬ (p * p ∣ primorial n) := by
  induction n with
  | zero =>
    intro h
    simp only [primorial] at h
    have := Nat.le_of_dvd (by omega) h
    have hp2 := hp.1
    have hmul : 2 * 2 ≤ p * p := Nat.mul_le_mul hp2 hp2
    omega
  | succ n ih =>
    simp only [primorial]
    cases hb : isPrimeBool (n + 1) with
    | false =>
      exact ih
    | true =>
      simp only [ite_true]
      intro hdvd
      have hq : IsPrime (n + 1) := (isPrimeBool_iff (n + 1)).mp hb
      have hnd_n : ¬ (p ∣ primorial n) → False := by
        intro hnd
        have hpd : p ∣ (n + 1) * primorial n :=
          Nat.dvd_trans (Nat.dvd_mul_right p p) hdvd
        cases prime_dvd_mul hp hpd with
        | inl hpq =>
          cases hq.2 p hpq with
          | inl h1 => have := hp.1; omega
          | inr heq =>
            have hmul : (n + 1) * (n + 1) ∣ (n + 1) * primorial n := by
              rw [heq] at hdvd; exact hdvd
            have hpos : 0 < n + 1 := by omega
            have hdiv : n + 1 ∣ primorial n := (Nat.mul_dvd_mul_iff_left hpos).mp hmul
            exact hnd (by rw [heq]; exact hdiv)
        | inr hpn => exact hnd hpn
      have hp_dvd_n : p ∣ primorial n :=
        Classical.byContradiction (fun hnd => hnd_n hnd)
      by_cases hle : p ≤ n
      · have hne : p ≠ n + 1 := by omega
        have hcop : Nat.gcd p (n + 1) = 1 := by
          cases hp.2 _ (Nat.gcd_dvd_left p (n + 1)) with
          | inl h1 => exact h1
          | inr hpeq =>
            exfalso
            have hd : p ∣ n + 1 := by rw [← hpeq]; exact Nat.gcd_dvd_right p (n + 1)
            cases hq.2 p hd with
            | inl h1 => have := hp.1; omega
            | inr heq => exact hne heq
        have hcop_sq : Nat.gcd (p * p) (n + 1) = 1 :=
          Nat.Coprime.mul_left hcop hcop
        exact ih (Nat.Coprime.dvd_of_dvd_mul_left hcop_sq hdvd)
      · -- p > n: p cannot divide primorial n!
        have hnot_dvd : ∀ m : Nat, m < p → ¬ (p ∣ primorial m) := by
          intro m
          induction m with
          | zero =>
            intro _ h
            simp only [primorial] at h
            have := Nat.le_of_dvd (by omega) h
            have := hp.1; omega
          | succ m ihm =>
            intro hlt h
            simp only [primorial] at h
            cases hbm : isPrimeBool (m + 1) with
            | false =>
              simp [hbm] at h
              exact ihm (by omega) h
            | true =>
              simp [hbm] at h
              cases prime_dvd_mul hp h with
              | inl hpm =>
                have := Nat.le_of_dvd (by omega) hpm
                omega
              | inr hpr => exact ihm (by omega) hpr
        exact hnot_dvd n (by omega) hp_dvd_n

/-- Elementary existence of a prime divisor for every `m >= 2`. -/
private theorem exists_prime_dvd {m : Nat} (hm : 2 ≤ m) : ∃ p, IsPrime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hp : IsPrime m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · have hcomp : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hno
        apply hp
        refine ⟨hm, fun d hd => ?_⟩
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = m
          · exact Or.inr h2
          · exact absurd ⟨d, hd, h1, h2⟩ hno
      rcases hcomp with ⟨d, hdvd, hne1, hnem⟩
      have hpos : 0 < d := by
        cases d with
        | zero => simp only [Nat.zero_dvd] at hdvd; omega
        | succ d' => omega
      have hd_lt : d < m := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hnem
      rcases ih d hd_lt (by omega) with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdvd⟩

/-- **Theorem 4 (`primorial_add_prime_pow_iff`):**
For ALL `n, k, q, e : Nat` with `2 ≤ k`, `k ≤ n`, `IsPrime q`, and `1 ≤ e`:
if `primorial n + k = q ^ e`, then **`k = q`**, **`2 ≤ e`**, and
**`primorial n = q * (q ^ (e - 1) - 1)`**. -/
theorem primorial_add_prime_pow_forces_prime {n k q e : Nat}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (hq : IsPrime q) (he1 : 1 ≤ e)
    (heq : primorial n + k = q ^ e) :
    k = q ∧ 2 ≤ e ∧ primorial n = q * (q ^ (e - 1) - 1) := by
  -- Every prime divisor p of k must equal q
  have hall_p : ∀ p, IsPrime p → p ∣ k → p = q := by
    intro p hp hpk
    have hpn : p ≤ n := Nat.le_trans (Nat.le_of_dvd (by omega) hpk) hkn
    have hpp : p ∣ primorial n := prime_dvd_primorial hp hpn
    have hps : p ∣ primorial n + k := Nat.dvd_add hpp hpk
    rw [heq] at hps
    cases prime_dvd_pow hp hq hps with
    | inl h => exact h
    | inr h0 => omega
  -- k has at least one prime divisor, so q ∣ k
  rcases exists_prime_dvd hk2 with ⟨p0, hp0, hp0k⟩
  have hp0_eq : p0 = q := hall_p p0 hp0 hp0k
  have hqk : q ∣ k := by rwa [← hp0_eq]
  -- If e = 1, primorial n + k = q <= k contradicts primorial n > 0
  have he2 : 2 ≤ e := by
    by_cases h1 : e = 1
    · subst h1
      rw [Nat.pow_one] at heq
      have hpos := primorial_pos n
      have hq_le_k : q ≤ k := Nat.le_of_dvd (by omega) hqk
      omega
    · omega
  -- Therefore q * q ∣ q ^ e = primorial n + k
  have hq2_sum : q * q ∣ primorial n + k := by
    rw [heq]
    have hsplit : q ^ e = (q * q) * q ^ (e - 2) := by
      calc q ^ e = q ^ (2 + (e - 2)) := by congr 1; omega
        _ = q ^ 2 * q ^ (e - 2) := Nat.pow_add q 2 (e - 2)
        _ = (q * q) * q ^ (e - 2) := by rw [Nat.pow_succ, Nat.pow_one]
    exact ⟨q ^ (e - 2), hsplit⟩
  -- Write k = q * t; if t >= 2, t has a prime divisor r -> r = q -> q*q | k -> q*q | primorial n!
  rcases hqk with ⟨t, ht⟩
  have ht1 : t = 1 := by
    have ht_pos : 0 < t := by
      cases t with
      | zero => simp at ht; omega
      | succ t' => omega
    by_cases h : t = 1
    · exact h
    · exfalso
      rcases exists_prime_dvd (by omega : 2 ≤ t) with ⟨r, hr, hrt⟩
      have hrk : r ∣ k := Nat.dvd_trans hrt (ht ▸ Nat.dvd_mul_left t q)
      have hrq : r = q := hall_p r hr hrk
      subst hrq
      have hq2_k : r * r ∣ k := by
        rw [ht]
        exact (Nat.mul_dvd_mul_iff_left (by have := hr.1; omega)).mpr hrt
      have hq2_p : r * r ∣ primorial n := (Nat.dvd_add_left hq2_k).mp hq2_sum
      exact primorial_not_sq_dvd hr n hq2_p
  have hk_eq : k = q := by rw [ht, ht1, Nat.mul_one]
  have hprim_eq : primorial n = q * (q ^ (e - 1) - 1) := by
    have hpow : q ^ e = q * q ^ (e - 1) := by
      calc q ^ e = q ^ (1 + (e - 1)) := by congr 1; omega
        _ = q ^ 1 * q ^ (e - 1) := Nat.pow_add q 1 (e - 1)
        _ = q * q ^ (e - 1) := by rw [Nat.pow_one]
    have hge1 : 1 ≤ q ^ (e - 1) := Nat.one_le_pow _ _ (by have := hq.1; omega)
    rw [hk_eq, hpow] at heq
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  exact ⟨hk_eq, he2, hprim_eq⟩

/-- **Theorem 5 (`not_primePow_of_not_prime`):**
For ALL `n, k : Nat` with `2 ≤ k ≤ n` and `¬ IsPrime k` (including ALL composite `k`
and ALL prime powers `p^r` with `r >= 2`!), **`¬ IsPrimePow (primorial n + k)`**. -/
theorem not_primePow_of_not_prime {n k : Nat} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hnp : ¬ IsPrime k) : ¬ IsPrimePow (primorial n + k) := by
  rintro ⟨q, e, hq, he1, heq⟩
  have ⟨hkq, _, _⟩ := primorial_add_prime_pow_forces_prime hk2 hkn hq he1 heq
  subst hkq
  exact hnp hq

/-- **Theorem 6 (`small_witnesses_ok`):**
Exact kernel-verified small hits (`0` axioms):
- `2# + 2 = 4 = 2^2`
- `3# + 3 = 9 = 3^2`
- `4# + 2 = 8 = 2^3`
- `4# + 3 = 9 = 3^2`. -/
theorem small_witnesses_ok :
    primorial 2 + 2 = 2 ^ 2 ∧
    primorial 3 + 3 = 3 ^ 2 ∧
    primorial 4 + 2 = 2 ^ 3 ∧
    primorial 4 + 3 = 3 ^ 2 := by
  decide

end Mathoverflow521079
