# Binary prime sums modulo powers of the variable over finite fields

Ruiyi Zhang

DOI: [10.5281/zenodo.24945999](https://doi.org/10.5281/zenodo.24945999)  
Lean (Palomar): [PALOMAR-2026-12-08-000015](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000015), verified at commit
[`945b8b2282a3a3c4276595d70515e1de755957af`](https://github.com/ryzfsu/binary-prime-sums-modulo-variable-powers/tree/945b8b2282a3a3c4276595d70515e1de755957af) of the `palomar` branch
(its Lean files are identical to [`lean/`](lean/) on `main`)

Repository: https://github.com/ryzfsu/binary-prime-sums-modulo-variable-powers

Lean formalization: [source and build instructions](lean/README.md). Palomar entry pending.

The Lean package proves that every residue class modulo $`X^k`$ contains a sum of two monic irreducibles in prescribed adjacent degrees when $`q^{n-k}`$ is large enough. The proof counts twisted fibres and then bounds the residue classes missed by primes.

**Background.** Bender and Pollack (arXiv:0912.1702, Theorem 1.1) treat the same summand degrees for individual monic targets over odd fields in the large-field limit. Sawin and Shusterman note that their method gives polynomial Goldbach in odd characteristic p when q > 685090 p^2; Gou, Wang and Xu give a pointwise asymptotic over fixed odd fields of order greater than 10^200; a preprint of CappuChira gives one for odd prime powers q >= 27,435,716. This work asks only for one representable target in each residue class modulo X^k, but holds for every finite field with q >= 3, including characteristic two, under the explicit condition above. The needed square-root bound for Dirichlet L-polynomials modulo X^k is Weil's; here it is proved by a Stepanov-Bombieri point count on a twisted Lang tower.

## Main theorem

Let $`K`$ be a finite field of cardinality $`q \ge 3`$. Let $`n`$ and $`k`$ be natural numbers with $`7 \le n`$, $`k \le n`$, and $`(4q+10)n^2 \le q^{n-k}`$. For every polynomial $`A`$ over $`K`$, there exist monic irreducible polynomials $`P`$ and $`Q`$ over $`K`$ of degrees $`n-1`$ and $`n`$, respectively, such that $`P+Q`$ is monic of degree $`n`$ and $`X^k`$ divides $`P+Q-A`$.

## Lean formalization

The Palomar registry entry [PALOMAR-2026-12-08-000015](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000015) registers commit 945b8b2282a3a3c4276595d70515e1de755957af of the `palomar` branch.

Lean represents the field by `Field K` and `Fintype K`, with `q = Fintype.card K`. The variables `n` and `k` are natural numbers, and `n-k` uses natural subtraction. The witnesses belong to `primes K (n-1)` and `primes K n`. These finite sets consist of the monic irreducible polynomials of the indicated degrees. The conclusion places `P+Q` in `monics K n` and asserts `X^k ∣ P+Q-A`.

The Lean endpoint is `BinaryPrimeSums.prime_sums_mod_X_pow`.

The auxiliary declarations are `BinaryPrimeSums.prime_sums_mod_X_pow_of_fibre_counts` and `BinaryPrimeSums.prime_sums_mod_X_pow_of_root_bound`.

The source is in `source/main.tex` and the Lean project is in `lean/`.

The toolchain and Mathlib revisions are pinned in `lean-toolchain` and `lake-manifest.json`.

```sh
cd lean
sha256sum -c SOURCE-SHA256SUMS
lake -R -Kstrict=true build Solution SolutionAxioms
lake -R build Challenge
lake env leanchecker Solution
lake comparator
```

The main theorem uses exactly `propext`, `Classical.choice` and `Quot.sound`.

| Paper | Lean |
| --- | --- |
| Theorem 1.1 | `BinaryPrimeSums.prime_sums_mod_X_pow` |
| Lemma on the auxiliary polynomial | `BinaryPrimeSums.LangTorsor.tower_bombieri_auxiliary` |
| Lemma on fibre counts | `BinaryPrimeSums.LangTorsor.tower_fibre_upper` |

## Citation

Ruiyi Zhang, *Binary prime sums modulo powers of the variable over finite fields* (2026). Preprint, Zenodo. https://doi.org/10.5281/zenodo.24945999

```bibtex
@misc{zhang2026binaryprimesums,
  author = {Zhang, Ruiyi},
  title = {Binary prime sums modulo powers of the variable over finite fields},
  year = {2026},
  publisher = {Zenodo},
  note = {Preprint},
  doi = {10.5281/zenodo.24945999},
  url = {https://doi.org/10.5281/zenodo.24945999}
}
```

## License

The paper is licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The Lean code is licensed under [Apache-2.0](LICENSES/Apache-2.0.txt).
