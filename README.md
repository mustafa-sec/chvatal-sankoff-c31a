# A certified deterministic lower bound for the binary Chvátal–Sankoff constant

For two independent fair binary strings of equal length, the limiting expected length of a longest common subsequence, divided by the input length, is **at least 6497/8192 = 0.7930908203125**. This exceeds the 2024 bound of 0.792665992 by exactly 0.0004248283125. The exact constant remains open. [Five-page preprint](paper/main.pdf) · [Literature and comparison](NOTICE.md)

**Author** Mustafa Ahmed · **Affiliation** Independent Researcher · [ORCID 0009-0006-7874-8328](https://orcid.org/0009-0006-7874-8328) · [Canonical repository](https://github.com/mustafa-sec/chvatal-sankoff-c31a)

[Zenodo preprint and source archive for v1.0.0](https://doi.org/10.5281/zenodo.24841988)

## What Lean proves

Let `M(n)` be the sum of ordinary LCS lengths over the ordered pairs of binary strings of length `n`. For every pair of natural numbers `a,b` satisfying `8192a < 6497b`, the inequality `an 4^n < b M(n)` holds for every sufficiently large `n`. The rational-cut theorem is [Conclusion.binaryChvatalSankoff](Limit.lean). [Optimality.lean](Optimality.lean) identifies the computed LCS with the maximum over common subsequences.

The matching policy reads one tape at a time, choosing the tape before it sees the fresh bit. A moving frontier certifies an attainable subsequence. The integer potential pays for its expected growth. Randomly orienting independent blocks controls tape imbalance, and clipping turns the gain into an ordinary equal-length LCS bound. The orientation average is exact.

| Certificate quantity | Value |
| --- | ---: |
| Active window and passive buffer | 14 and 2 bits |
| Canonical rows × profiles | 32,768 × 16,384 |
| States checked | 536,870,912 |
| Minimum and maximum Bellman numerator | 6,497 and 6,503 |
| Minimum and maximum potential | −12,999 and 80,806 |
| Violations at the claimed numerator 6,497 | 0 |
| Violations at numerator 6,498 with the same potential | 39,479 |

## Reproduce the certificate

Use the pinned Lean 4.36.0 toolchain with Lake and `leanchecker`, Python 3.9 or newer, and a C++17 compiler. The witness generator targets little-endian hosts with 16-bit shorts and arithmetic signed right shift, as provided by Clang and GCC on common 64-bit platforms. Allow several GiB each of working disk and RAM. The source distribution omits generated build products.

```sh
shasum -a 256 -c SHA256SUMS.txt
./verify_all.sh
```

1. Scan the Lean sources for unproved declarations and native decision shortcuts. Rebuild the integer potential at denominator 8,192 using four workers. The generator stops after sweep 85. The 1,073,741,824-byte residual table has SHA-256 `dbc713014f7449a06236fe42c4bf1751e830ea20e7c99c5cdb5a4bcd684c0925`.
2. Recompute both successor actions for every canonical state in C++. Replay all states independently with packed integer arithmetic in Python. Both paths check the negative control at 6,498. Small scalar and finite-tape tests exercise indexing and the transcript argument.
3. Build the named Lake targets in sequence. Pack the potential into 512 numeral modules and prove each of the 32,768 row inequalities by kernel reduction. The row, coverage and range checks use bounded worker pools. The semantic modules build in dependency order with one Lean worker per compile.
4. Replay the generated proof modules with `leanchecker -v` and run the axiom inventory in [Audit.lean](Audit.lean). The allowed core axioms are propositional extensionality, classical choice and quotient soundness. The mathematical proofs use the core library. The proof generators additionally use Lean's compiler API. The project has no Mathlib dependency.

The [release verification record](verification.txt) reports the numerical counts, proof replay and exported axioms. The PDF was built with TeX Live 2026 by running the following commands in the `paper` directory.

```sh
export SOURCE_DATE_EPOCH=1796342400
pdflatex -halt-on-error main.tex
bibtex main
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The [MIT license](LICENSE) covers the source distribution. Citation metadata are in [CITATION.cff](CITATION.cff).
