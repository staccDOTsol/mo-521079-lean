> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# MathOverflow 521079 (Lean 4.37.1)

Standalone, zero-import Lean `4.37.1` formalization targeting `google-deepmind/formal-conjectures#12855` (MathOverflow 521079: prime powers of the form `n# + k` for `2 <= k <= n`).

Author: [@staccoverflow](https://x.com/staccoverflow)

## Contents

- `MO521079.lean` (`346` lines, `13,743` bytes, SHA256 `67a76b2bc143f005ec01669089d5570fe600efd9b72504a735673abc056f56d1`)
  - Zero imports (no Mathlib, no Std)
  - Zero `sorry`, zero `native_decide`, zero errors, zero warnings under `-DautoImplicit=false`

## Proved Theorems

1. `Mathoverflow521079.isPrimeBool_iff`: Exact equivalence between computable `isPrimeBool p` and `IsPrime p`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
2. `Mathoverflow521079.primorial_pos`: `0 < primorial n` for all `n : Nat`.
   Axioms: `[propext]`.
3. `Mathoverflow521079.prime_dvd_primorial`: Every prime `p <= n` divides `primorial n`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
4. `Mathoverflow521079.primorial_not_sq_dvd`: Every primorial is squarefree (`IsPrime p -> ¬ (p * p ∣ primorial n)`).
   Axioms: `[propext, Classical.choice, Quot.sound]`.
5. `Mathoverflow521079.primorial_add_prime_pow_forces_prime`: For all `2 <= k <= n`, prime `q`, and `1 <= e`, if `primorial n + k = q ^ e`, then `k = q`, `2 <= e`, and `primorial n = q * (q ^ (e - 1) - 1)`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
6. `Mathoverflow521079.not_primePow_of_not_prime`: For all `2 <= k <= n` with `¬ IsPrime k` (including all composite `k` and all higher prime powers `p^r`, `r >= 2`), `¬ IsPrimePow (primorial n + k)`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
7. `Mathoverflow521079.small_witnesses_ok`: Kernel-verified small hits `2# + 2 = 2^2`, `3# + 3 = 3^2`, `4# + 2 = 2^3`, `4# + 3 = 3^2`.
   Axioms: none (`0` axioms).

## Docstring Notes

The `.lean` file is kept byte-for-byte identical to the audited build:

- The header comment at lines 19-20 and theorem comment write `primorial_add_prime_pow_iff`; the actual theorem name is `primorial_add_prime_pow_forces_prime`.
- The header comment at line 29 writes `small_witness_n2_n3`; the actual theorem name is `small_witnesses_ok`.

## Honest Scope

This formalization proves unconditionally that `primorial n + k` (`2 <= k <= n`) can be a prime power only when `k = q` is prime and `primorial n = q * (q^(e-1) - 1)` with `e >= 2`, completely excluding every composite `k` (including all higher prime powers `p^r`, `r >= 2`). Whether only finitely many prime hits `(n, q)` exist remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO521079.lean
shasum -a 256 -c SHA256SUMS.txt
```
