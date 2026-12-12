# Manuscript

[Read the paper](paper.pdf) or download the [portable LaTeX archive](source.zip).
The unbranded manuscript leaves authorship and affiliations unset. Supply
the actual submission metadata before depositing it with a publication
service. No submission has been made.

`main.tex` is the entry point. The only other input is `tables.tex`, generated
from the public run records by [the table script](../scripts/paper_data.py).
References are typeset in the document. There is no external bibliography,
figure directory, network dependency or shell escape.

From the project root with Python 3.10+ and pdfLaTeX on the path, run

```sh
python3 scripts/paper_data.py --check
python3 scripts/build_paper.py --check
```

The second command opens the actual zip, verifies both source members and
compiles them in an isolated directory. Use `--bitwise` on the same TeX
distribution to check PDF identity. Without flags it regenerates both
outputs. Standard TeX packages include Latin Modern, AMS fonts, amsmath,
geometry, booktabs and hyperref.

The evidence record distinguishes [implementation review](../docs/review.md)
from [manuscript review](review.md).

## Paper checks

The reference list was checked against the arXiv records and the original
publication list for Bryant's 1986 paper. Appendix F.4 and Table S2 of
[the upstream paper](https://arxiv.org/pdf/2611.09822v3#page=31) identify
the 25-bit non-kickmix construction and the assumptions behind its historical
comparison. The text also cites the exact source revisions used for the
reference program, experiment protocol, Qualtran and QLOOM. Git links in
the manuscript refer to immutable revisions.

The production build uses a local script so readers can rebuild with just
Python and pdfLaTeX. The independent archive comparison uses the
[X Factor paper integration](https://github.com/nazeeh111/X-Factor/blob/45fef7e96c6bfeaa657dfe7e4381d8e22ce9542a/integrations/paper.py).
Both builds produced byte-identical source archives and PDFs with pdfTeX
1.40.29 on TeX Live 2026. All twelve final pages were rendered and
visually checked. All seventeen fonts are embedded. The final log has
no missing characters, unresolved citations or overfull boxes.
