# Contributions and source notices

**L1nD1N** set the research question and acceptance criteria and controls dissemination. **OpenAI Codex (AI co-author)** is credited alongside L1nD1N in the manuscript and citation record.

| Contributor | Role |
|---|---|
| OpenAI Codex and its parallel agents | Designed and developed the constrained comparison, oscillator construction, two transfer laws, curvature tests and local metric estimates. Implemented the Lean proofs, independent computational checks and reproducibility tooling. Wrote the manuscript and compared the claims with the literature. Separate agents reviewed signs, endpoint estimates, gauge issues and agreement of the formal statements with the text. |
| Claude Opus 5.6, Anthropic | Reviewed the meaning of the incident normalization and the clock, the distinction between coefficient growth and a physical signal, and the low-frequency change of basis and limiting matrix. |
| Gemini Neon, Google | Contributed a separate derivation and critical checks of the spatial-mode comparison, normalization, endpoint limits, the scope of low-frequency claims and the distinction between individual columns and the largest gain. |

AI names identify the systems involved. These credits describe technical work. They imply no endorsement, external peer review or independent legal ownership by a model.

## Source and license notes

- The original Lean modules, verification scripts and computational checks are covered by the [MIT license](LICENSE). The Lake configuration and audit utilities adapt the [earlier verification project at e18d562](https://github.com/L1nD1N/bianchi-vi-essential-attractor/tree/e18d56274ec981f2adede12c464d4758ab053489). Its MIT notice and those of the preceding tools have the same copyright line and terms reproduced in [LICENSE](LICENSE). No earlier proof library is bundled or required.
- The original text, LaTeX source and figure are licensed under [CC BY 4.0](LICENSE-TEXT.md). The figure uses STIX fonts distributed with Matplotlib. The [font notice](licenses/STIX.txt) is included. The typeset document also embeds font subsets from the TeX distribution. Font terms remain with their licensors.
- Mathlib and the remaining packages in [the Lake manifest](Proof/lake-manifest.json) are separate dependencies subject to their own licenses. The compilers, proof checkers, Python libraries and TeX engine are external tools.
- Published equations, related results and the two earlier background inputs are identified in the [literature comparison](PRIOR_ART.md) and the [paper](paper/paper.pdf). No third-party articles, model transcripts, private credentials, generated dependency checkouts or precompiled proofs are distributed.
