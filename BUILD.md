# Build

The manuscript uses AMS-LaTeX, mathtools, xurl and hyperref. Run `latexmk -pdf main.tex` from `source/`.

Use the Lean toolchain and Mathlib revision pinned under `lean/`. From that directory run:

```sh
sha256sum -c SOURCE-SHA256SUMS
lake exe cache get
lake -R -Kstrict=true build Solution SolutionAxioms
lake -R build Challenge
lake env leanchecker Solution
lake comparator
```

The main theorem uses `propext`, `Classical.choice` and `Quot.sound`.
