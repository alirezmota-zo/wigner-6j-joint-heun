# Joint spectra of Wigner 6j cuts and commuting Heun operators

**Lean supplement of 27 December 2026.** [Arm polynomials, interpolation and cyclicity](formal/2026-12-27/README.md) gives the exact assumptions, conclusions and replay instructions. The manuscript and its archived proof files are unchanged.

**Revision of 26 December 2026.** The joint multiplicities and explicit Newton intertwiner also appear in [Three rectangular cuts, Proposition B.1 and proof](https://github.com/alirezmota-zo/wigner-6j-three-cuts/blob/4f1465aede44c5ec7bfac29b4a77d4b0f0fc2f40/ThreeCuts-revised.pdf). This manuscript develops simplicity and the full-chain comparison with the scalar shift.

**Ali Reza Motavalli** · Independent researcher · Revised unrefereed preprint, 26 December 2026 · [ORCID](https://orcid.org/0009-0002-7640-125X) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

[Read the paper](JointHeun.pdf) · [Download the LaTeX source and verification archive](JointHeun-source-and-checks.zip) · [SHA-256 digests](SHA256SUMS)

One reversal and scaling of a Newton basis intertwines the concentration and centered Heun operators across all three recoupling cuts for every real q > 0. The revision establishes that the actual full Heun chains have multiplicities at most two, with double eigenvalues exactly the Heun labels of the interior concentration pairs. The three chains have a common double-root set of size equal to the minimum triangle slack. The monic gcd of the two arm characteristic polynomials is the polynomial of these common double eigenvalues, including q = 1, ties and empty interior.

## Verification and scope

The archive contains 86 Lean 4.34.1 modules with pinned Mathlib, strict compilation and native replay, and 5,400 independent exact arm-pair polynomial checks. The actual full-chain multiplicity, real characteristic-polynomial splitting, double-root equivalence, and three-chain double-root-set triality are Lean-checked. The explicit gcd factorization is a written algebraic consequence; the elliptic-kernel comparison remains analytical. The original combined 77-module Lean presentation is retained. The manuscript explicitly credits Terwilliger's Leonard-pair framework and Tabrizi's single-chain Krawtchouk–Leonard no-spurious-doublet precedent; the extension uses the direct crossing-entry argument for the three q-Racah cuts and identifies their actual common double eigenvalues.

The preceding public manuscript is retained at the immutable [prior main commit](https://github.com/alirezmota-zo/wigner-6j-joint-heun/tree/4769a63c41ace7646b7f7b8ac4bfe9876581f27e).

## Authorship and AI assistance

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.**  OpenAI ChatGPT and Codex assisted with mathematical development, formalization, calculation and drafting; Google Gemini assisted with mathematical critique and refinement. The manuscript has not undergone independent human peer review.

## Revision record

OpenAI Codex assisted with the citation review, editing and typesetting of this revision. The [revision record](REVISION-2026-12-26.md) distinguishes these edits from the earlier proof checks. The original contribution disclosures remain in the manuscripts.

---

[Voluntary gifts](https://alirezmota-zo.github.io/donate)
