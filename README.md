# Binary prime sums modulo powers of the variable over finite fields

Ruiyi Zhang

The Lean package proves that a sufficiently large polynomial residue class contains a sum of two monic irreducibles in prescribed adjacent degrees. The proof counts twisted fibres and then bounds the residue classes missed by primes.

## Main theorem

Let $`K`$ be a finite field of cardinality $`q \ge 3`$. Let $`n`$ and $`k`$ be natural numbers with $`7 \le n`$, $`k \le n`$, and $`(4q+10)n^2 \le q^{n-k}`$. For every polynomial $`A`$ over $`K`$, there exist monic irreducible polynomials $`P`$ and $`Q`$ over $`K`$ of degrees $`n-1`$ and $`n`$, respectively, such that $`P+Q`$ is monic of degree $`n`$ and $`X^k`$ divides $`P+Q-A`$.

## Lean

Lean represents the field by `Field K` and `Fintype K`, with `q = Fintype.card K`. The variables `n` and `k` are natural numbers, and `n-k` uses natural subtraction. The witnesses belong to `primes K (n-1)` and `primes K n`. These finite sets consist of the monic irreducible polynomials of the indicated degrees. The conclusion places `P+Q` in `monics K n` and asserts `X^k ∣ P+Q-A`.

The Lean endpoint is `BinaryPrimeSums.prime_sums_mod_X_pow`.

The auxiliary declarations are `BinaryPrimeSums.prime_sums_mod_X_pow_of_fibre_counts` and `BinaryPrimeSums.prime_sums_mod_X_pow_of_root_bound`.

The toolchain and Mathlib revisions are pinned in `lean-toolchain` and `lake-manifest.json`.

```sh
sha256sum -c SOURCE-SHA256SUMS
lake -R -Kstrict=true build Solution SolutionAxioms
lake -R build Challenge
lake env leanchecker Solution
lake comparator
```
