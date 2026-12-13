# Citation-resolution decisions

13 December 2026. AI-assisted preparation under Willy Nilsson's direction. These are bounded source-identity checks, not independent human review or exhaustive literature review.

| Citation | Decision and evidence |
|---|---|
| Mal'cev, *On some classes of infinite soluble groups* (1951) | Retained the original article and added its [primary MathNet record](https://www.mathnet.ru/eng/sm5675): Mat. Sbornik 28(70):3, 567–588. Rejected the automatically suggested DOI `10.1112/plms/s3-18.3.495`, which identifies a different paper on residual properties. That DOI is not used in the manuscript or bibliography. |
| Choquet–Deny, *Sur l'équation de convolution μ=μ∗σ* (1960) | Retained the original C. R. Acad. Sci. Paris 250, 799–801 citation. Entry 2 of the bibliography in [Deny's contemporary 1959–1960 lecture](https://www.numdam.org/item/SBCD_1959-1960__4__A5_0/) corroborates it. Rejected the automatically suggested DOI `10.1142/9789812567130_0014`, whose title does not match the cited original. No DOI is asserted. The Numdam page is corroborating bibliographic evidence, not the original article. |
| Nilsson, *Exponential height and the spaced polynomial property* | Updated to the already-published [certXiv:2612.00064, version 2](https://certxiv.org/abs/certxiv:2612.00064/exponential-height-and-the-spaced-polynomial-property). Willy Nilsson is the responsible author; ChatGPT/Codex technical credit is retained in the note. |
| `@alinamuliak`, independent ordinary-polynomial proof submission | Retained the [exact public GitHub pull-request URL](https://github.com/lefttosolve2/open-math-agents/pull/257713). No inferred journal identifier or DOI is added. |

The two rejected matches were suggested as verified by the citation-resolution service, but their source identities did not match the manuscript. They were therefore not adopted. The committed `references.bib` contains all 12 manuscript bibliography keys; its original references are not silently replaced by title-similar works.
