# Credits

The-Anh Vu-Le maintains the project and is the author of the accompanying manuscript. The [bibliography](paper/references.tex) and [prior work](prior-work.md) identify the sources of the objectives, hardness assumptions and approximation methods.

## Development and review on December 25, 2026

The session began at 16:55 Pacific time. OpenAI Codex with GPT-6 used the [formalize-math-paper workflow](https://github.com/vltanh/formalize-math-paper) version 4.8.3, Lean and Mathlib 4.37.1, Python and pdfLaTeX. Separate automated reviews covered the reduction arguments, the approximation and depth proofs, and the literature search. The project used local computation. Total time across the original development, token usage and spending were not tracked.

The proof checks included the full library audit, Comparator with Lean and NanoDa, and verified replay of the exported solution with con-ron. The [independent tests](verification.md#independent-calculations) check mathematical identities and implementations on small instances. Review was automated. The paper arguments outside the formal statements require mathematical review.
