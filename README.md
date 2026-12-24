# Joint spectra of Wigner 6j cuts and commuting Heun operators

**Ali Reza Motavalli** · Independent researcher · Revised unrefereed preprint, 25 December 2026 · [ORCID](https://orcid.org/0009-0002-7640-125X) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

[Read the paper](JointHeun.pdf) · [Download the LaTeX source and verification archive](JointHeun-source-and-checks.zip) · [SHA-256 digests](SHA256SUMS)

One reversal and scaling of a Newton basis intertwines the concentration and centered Heun operators across all three recoupling cuts for every real q > 0. The revision establishes that the actual full Heun chains have multiplicities at most two, with double eigenvalues exactly the Heun labels of the interior concentration pairs. The three chains have a common double-root set of size equal to the minimum triangle slack. The monic gcd of the two arm characteristic polynomials is the polynomial of these common double eigenvalues, including q = 1, ties and empty interior.

## Verification and scope

The archive contains 86 Lean 4.34.1 modules with pinned Mathlib, strict compilation and native replay, and 5,400 independent exact arm-pair polynomial checks. The actual full-chain multiplicity, real characteristic-polynomial splitting, double-root equivalence, and three-chain double-root-set triality are Lean-checked. The explicit gcd factorization is a written algebraic consequence; the elliptic-kernel comparison remains analytical. The original combined 77-module Lean presentation is retained. Historical comparisons and priority are separate from kernel verification. The manuscript explicitly credits Terwilliger's Leonard-pair framework and Tabrizi's single-chain Krawtchouk–Leonard no-spurious-doublet precedent; the extension uses the direct crossing-entry argument for the three q-Racah cuts and identifies their actual common double eigenvalues.

The preceding public manuscript is retained at the immutable [prior main commit](https://github.com/alirezmota-zo/wigner-6j-joint-heun/tree/4769a63c41ace7646b7f7b8ac4bfe9876581f27e).

## Authorship and AI assistance

The author contributed to problem selection, critical interrogation of intermediate arguments and direction of solution strategies. OpenAI ChatGPT and Codex assisted with mathematical development, formalization, calculation and drafting; Google Gemini assisted with mathematical critique and refinement. The manuscript has not undergone independent human peer review.
