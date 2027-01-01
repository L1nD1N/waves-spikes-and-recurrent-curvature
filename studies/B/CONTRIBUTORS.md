# Contributions and source notices

**L1nD1N** set the research question, the verification standard and the stopping point. **OpenAI Codex (AI co-author)** is credited alongside L1nD1N in the manuscript and citation record.

| Contributor | Work on this manuscript |
|---|---|
| OpenAI Codex and its parallel agents | Developed the exact quotient density, both signed measurement determinants, the common-return argument, the real-event estimate, the finite propagation radius and the compact-data construction. Implemented the Lean proofs and numerical checks, wrote the paper, and performed source, statement and reproducibility audits. Separate agents challenged the interpretation, phase conventions, admissibility of data, proof dependencies and literature comparisons. |
| Gemini Neon, Google | Reviewed the determinant and normalization in separate analyses. Identified limitations of a relative tilt measurement near vanishing spatial drift. Checked the alternative area-and-shape measurement, the fixed-twist change of rows and the finite propagation argument. The final compact construction keeps the initial lapse fixed and solves the graph directly. |

The AI byline and credits describe work performed. They imply no endorsement, external peer review or independent legal ownership by an AI system. Credits for earlier work are retained in the linked upstream records. They do not imply participation in the current study.

## Incorporated sources

The [per-file inventory](evidence/upstream.json) lists 258 unchanged Lean files. The [Git comparison](evidence/upstream-comparison.json) matches them to committed objects.

| Source | Included material | Attribution |
|---|---|---|
| [Essential past attractor, e18d562](https://github.com/L1nD1N/bianchi-vi-essential-attractor/tree/e18d56274ec981f2adede12c464d4758ab053489) | 246 modules under `Proof/Bianchi*` including the individual limit-set and sampling results and upstream libraries | [Credits](https://github.com/L1nD1N/bianchi-vi-essential-attractor/blob/e18d56274ec981f2adede12c464d4758ab053489/CONTRIBUTORS.md), [MIT notice](licenses/essential-attractor-MIT.txt), [inherited notice](UPSTREAM-ATTRACTOR-LICENSE), [earlier notice](UPSTREAM-MIT.txt) |
| [One-transition analysis, df698c0](https://github.com/L1nD1N/exceptional-vi-wave-transfer/tree/df698c0712cad6b4a2e530e73ed7015ba63cb735) | 12 modules under `Proof/Transition` on the tilted equations, quotient and reconstruction | [Credits](https://github.com/L1nD1N/exceptional-vi-wave-transfer/blob/df698c0712cad6b4a2e530e73ed7015ba63cb735/CONTRIBUTORS.md), [MIT notice](licenses/wave-transfer-MIT.txt) |

The Lake configuration, verification drivers and kernel replay utility adapt the earlier projects' MIT-licensed tools. The paper retains the geometric conventions and adapts parts of the exposition and LaTeX layout of [the one-transition manuscript](https://github.com/L1nD1N/exceptional-vi-wave-transfer/tree/df698c0712cad6b4a2e530e73ed7015ba63cb735/paper), by L1nD1N and OpenAI Codex (AI co-author), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The spatial normalization is changed and the single-passage comparison is replaced with exact propagation on a fixed background. Earlier homogeneous estimates are cited where used.

## Terms

- The original Lean and Python sources use the [MIT license](LICENSE).
- The original paper, LaTeX, figure and explanatory text use [Creative Commons Attribution 4.0 International](LICENSE-TEXT.md).
- Mathlib and the other packages in the [Lake manifest](Proof/lake-manifest.json) are separate dependencies under their own licenses. The compilers, proof checkers, numerical libraries, TeX tools and fonts retain their own terms.
- Literature is cited in the [comparison](PRIOR_ART.md) and [bibliography](paper/references.tex). The bundle includes no third-party articles, downloaded package checkouts, precompiled proof artifacts, model transcripts or account information.
