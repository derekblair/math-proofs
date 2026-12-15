# Counting linear extensions and minimizing jumps

[Paper](paper.pdf) · [Plain TeX](paper.tex) · [Verification](../../VERIFY-176.md) · [Research reports](../../research/reports/2026-11-29-polyspace-poset-algorithms/)

For a finite labelled poset, the paper gives two deterministic algorithms using polynomial space. The first computes the entire jump histogram and the minimum jump number in $O^*(2.4889^n)$ bit time. The second computes the total number of linear extensions in $O^*(2.47144^n)$ bit time. The faster bound applies only to the total.

The six Lean certificates cover local identities and estimates. The general algorithms, their correctness and their cost analyses remain written mathematics. The verification record maps the certificates to the claims.

## Reproduction

Run these commands in this directory. The paper uses plain pdfTeX and no external figures. The independent finite checks require only Python 3 and its standard library.

~~~sh
pdftex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
python3 -I checks.py
~~~

The checks use exact fractions, direct permutations and small core decompositions. The exhaustive routines provide test oracles only. They do not implement the claimed complexity bounds.
