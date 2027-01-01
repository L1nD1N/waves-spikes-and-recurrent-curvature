# Contributions and source notices

**L1nD1N** set the research questions, scope and verification standard, requested independent checks and directed the comparison with the six collapse preprints. **OpenAI Codex (AI co-author)** is credited alongside L1nD1N on both manuscripts and in the citation record.

| Contributor | Role in these manuscripts |
|---|---|
| OpenAI Codex and its parallel agents | Developed the resonant trapping and approximation arguments, the exact nonlinear families and the two finite-window analyses. Implemented the Lean proofs, independent symbolic checks and reproducibility tests. Wrote the papers and documentation. Separate agent passes challenged the trapping, constraint matching, strength of the convergence, curvature calculations, geodesics and long-time estimates. Five reviews examined the scope, methods and formal interfaces of the collapse preprints. |
| Gemini Neon, Google | Contributed a separate analysis of the real Ehlers transformation, potential decay, equivalence under a spatial translation, drift of the concentration region and the limits of localization by a finite propagation radius. |

These credits describe actual contributions. They imply no organizational endorsement, peer review or independent legal ownership by an AI system. Credits for previous papers remain in their source records.

## Incorporated sources

The [per-file inventory](evidence/upstream.json) lists 389 unmodified Lean files. The [comparison record](evidence/upstream-comparison.json) identifies the committed Git blobs or archived files used as references.

| Source | Included material | Attribution |
|---|---|---|
| [The essential past attractor of exceptional vacuum Bianchi VI(-1/9), e18d562](https://github.com/L1nD1N/bianchi-vi-essential-attractor/tree/e18d56274ec981f2adede12c464d4758ab053489) | 240 modules with prefix `Proof/Bianchi`, including upstream results on the signed flow, transitions, sampling and the almost-everywhere limit set | [Credits](https://github.com/L1nD1N/bianchi-vi-essential-attractor/blob/e18d56274ec981f2adede12c464d4758ab053489/CONTRIBUTORS.md), [MIT](licenses/essential-attractor-MIT.txt), [inherited notice](UPSTREAM-ATTRACTOR-LICENSE), [earlier notice](UPSTREAM-MIT.txt) |
| [Spatial waves through a curvature transition, df698c0](https://github.com/L1nD1N/exceptional-vi-wave-transfer/tree/df698c0712cad6b4a2e530e73ed7015ba63cb735) | 130 modules with prefix `Proof/Transition/`, including the reduced variables and curvature functions | [Credits](https://github.com/L1nD1N/exceptional-vi-wave-transfer/blob/df698c0712cad6b4a2e530e73ed7015ba63cb735/CONTRIBUTORS.md), [MIT](licenses/wave-transfer-MIT.txt) |
| *Growth of a single constrained wave through recurrent curvature transitions*, L1nD1N and OpenAI Codex (AI co-author), 2026 | 19 modules with prefix `Proof/Repeated/`, including returns, the clock and the propagation radius. The source archive is identified by its digest in the comparison record. | [MIT](licenses/recurrent-waves-MIT.txt). The earlier study also credited Gemini Neon for additional analysis. |

[Routing](Proof/Nonlinear/Routing.lean) adapts the MIT-licensed itinerary work of the essential-attractor project to a terminal exceptional direction. The Lake configuration, proof-checking drivers and kernel replay utility adapt the earlier projects' MIT-licensed tools.

The two papers adapt the geometric conventions, parts of the reduction and LaTeX layout of [the one-transition manuscript](https://github.com/L1nD1N/exceptional-vi-wave-transfer/tree/df698c0712cad6b4a2e530e73ed7015ba63cb735/paper) and *Growth of a single constrained wave through recurrent curvature transitions*, by L1nD1N and OpenAI Codex (AI co-author), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The comparison of linearized waves has been replaced with nonlinear evolution, exact deformations and new observation domains. Citations appear at the points of use in the [spike](pulse/references.tex) and [recurrence](paper/references.tex) bibliographies.

## Terms

- The original Lean and Python sources use the [MIT license](LICENSE).
- The original manuscripts, LaTeX, figure and explanatory text use [Creative Commons Attribution 4.0 International](LICENSE-TEXT.md).
- Mathlib and the other packages listed by [Lake](Proof/lake-manifest.json) remain separate dependencies under their own licenses. Compilers, proof checkers, mathematical libraries, TeX tools and fonts retain their respective terms.
- The [literature comparison](PRIOR_ART.md) describes external results. There is no imported code from the six vacuum collapse preprints. The distribution contains no copies of external research papers, downloaded dependency trees, precompiled Lean files, model transcripts or account data.
