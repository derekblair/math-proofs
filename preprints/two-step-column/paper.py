"""Render the two-page note with ReportLab 4 and Liberation fonts.

Run python paper.py [font-directory] from any directory.
"""
from pathlib import Path
import sys

from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import letter
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

fonts = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("/usr/share/fonts/liberation")
for face, file in (("Body", "Serif-Regular"), ("Bold", "Serif-Bold"),
                   ("Label", "Sans-Bold"), ("Mono", "Mono-Regular")):
    pdfmetrics.registerFont(TTFont(face, str(fonts / f"Liberation{file}.ttf")))

ink, teal, grey, rule = map(HexColor, ("#162633", "#006A66", "#425664", "#B8CBC9"))
page = Canvas(str(Path(__file__).with_suffix(".pdf")), pagesize=letter, invariant=1)
page.setTitle("Two-step columns and signed differences")
page.setAuthor("Math Proofs")
page.setCreator("Two-step column note")
page.setSubject("A finite reduction for complete residue systems modulo a prime")
body = ParagraphStyle("Body", fontName="Body", fontSize=12.5, leading=17, textColor=ink)
left, right = 62, 550


def line(y):
    page.setStrokeColor(rule)
    page.setLineWidth(0.65)
    page.line(left, y, right, y)


def text(x, y, string, font="Label", size=10, color=teal):
    page.setFont(font, size)
    page.setFillColor(color)
    assert x + page.stringWidth(string, font, size) <= right + 1, string
    page.drawString(x, y, string)


def equation(y, string, size, color):
    x = (left + right - page.stringWidth(string, "Bold", size)) / 2
    text(x, y, string, "Bold", size, color)


def paragraph(top, string, bottom):
    block = Paragraph(string, body)
    _, height = block.wrap(right - left, 720)
    assert top - height >= bottom, (string, top - height)
    block.drawOn(page, left, top - height)


def heading(number, title):
    text(left, 741, "NUMBER THEORY     /     FINITE RESIDUE SYSTEMS", size=9)
    text(478, 741, f"NOTE     0{number} / 02", size=9, color=grey)
    line(729)
    text(left, 684, title, "Bold", 26, ink)
    line(56)
    text(left, 37, "Mathproofs.NumberTheory.TwoStepColumn", "Mono", 9, grey)
    text(487, 37, "LEAN  4.35.0", size=9)


heading(1, "Two-step columns and signed differences")
paragraph(663,
    "Fix a prime p and an integer shift σ with 0 &lt; σ &lt; p. A complete column E contains "
    "exactly one integer in each residue class modulo p. Assume its least element is zero. "
    "For each x in E, let y be the unique element of E congruent to x + σ modulo p. "
    "Let D(E) collect the signed steps y − x.", 590)
text(left, 566, "THEOREM")
paragraph(554,
    "If D(E) has exactly two elements, there are integers s and k with s &gt; 0, 0 &lt; k &lt; p and "
    "s coprime to p. The progression A = {0, s, …, s(p − 1)} is complete and", 514)
equation(487, "D(A) = D(E) = {−sk, s(p − k)}.", 19, teal)
paragraph(461,
    "Exactly k starting elements of E give the positive step. The remaining p − k give the "
    "negative step. Moreover E = sF for a nonnegative complete column F, and "
    "max E ≥ s(p − 1). Equality holds precisely when E = A.", 407)
text(left, 383, "COST AT THE CHOSEN SHIFT")
paragraph(371,
    "For an integer w and a positive modulus n, write [z] for the least nonnegative residue "
    "of z modulo n. Let g(E) be the maximum of [wd] over d in D(E). Then", 330)
equation(307, "g(A) = g(E) = max { [−wsk], [ws(p − k)] }.", 16, ink)
line(284)
text(left, 259, "EXAMPLE     /     p = 5,   σ = 1,   s = k = 2")
paragraph(246,
    "The two cycles below have different widths and different orders of steps. "
    "Their signed step sets agree. For n = 10 and w = 1, both −4 and 6 give residue 6.", 205)

for y, label, cycle in ((164, "E", [0, 6, 12, 8, 4, 0]), (99, "A", [0, 6, 2, 8, 4, 0])):
    text(left, y - 4, label, "Bold", 16, teal)
    for i, value in enumerate(cycle):
        x = 102 + 86 * i
        page.setFillColor(ink)
        page.setFont("Bold", 16)
        page.drawCentredString(x, y - 5, str(value))
        if i < 5:
            step = cycle[i + 1] - value
            color = teal if step > 0 else grey
            page.setStrokeColor(color)
            page.setLineWidth(0.9)
            page.line(x + 15, y, x + 70, y)
            for dy in (-3, 3):
                page.line(x + 65, y + dy, x + 70, y)
            text(x + 36, y + 8, "+6" if step > 0 else "−4", "Label", 10, color)
page.showPage()

heading(2, "Proof of the finite reduction")
text(left, 646, "1     THE CYCLE AND ITS TWO STEPS")
paragraph(633,
    "For i from 0 to p let x(i) represent iσ in E. The first and last elements are zero. "
    "The first p elements are distinct because σ is invertible modulo p, so they enumerate E. "
    "Uniqueness makes x(i + 1) the only eligible endpoint from x(i). Hence the cycle steps "
    "have image D(E) and their sum telescopes to zero.", 559)
paragraph(550,
    "Let L &lt; U be the two steps. Both are congruent to σ, so U − L = ps for some positive "
    "integer s. If k steps equal U then 0 &lt; k &lt; p, and summation gives", 512)
equation(486, "0 = pL + k(U − L) = p(L + ks).", 16, teal)
paragraph(468,
    "Thus L = −sk and U = s(p − k). Since L is nonzero modulo p, p does not divide s.", 442)
text(left, 421, "2     DIVISIBILITY AND WIDTH")
paragraph(408,
    "Starting from zero and adding steps divisible by s shows that every element is a multiple "
    "of s. Dividing by s gives p distinct nonnegative integers. Two equal residues in F would "
    "give equal residues in E after multiplication by s, so F is complete. Its maximum is at "
    "least p − 1. If all entries are at most p − 1, all p slots must be occupied. Multiplying "
    "back by s gives the bound and the equality case.", 316)
text(left, 296, "3     EXACT SIGNED DIFFERENCES")
paragraph(283,
    "Multiplication by s permutes the residues, so A is complete. An eligible difference in A "
    "has the form st with −p &lt; t &lt; p. Since st and −sk are both congruent to σ, cancellation "
    "gives t ≡ −k modulo p. The only possibilities are −k and p − k. The ordered index pairs "
    "(k, 0) and (0, p − k) realize both. This proves D(A) = D(E).", 210)
paragraph(201,
    "Taking the image under d → [wd] and then its maximum proves the cost formula even "
    "when the two residues coincide. If σ minimizes the cost of E, the minimum cost of A "
    "over all nonzero shifts is at most this common value.", 144)
line(124)
text(left, 102, "LEAN DECLARATIONS", size=9)
text(left, 83, "TwoStepColumn.two_step_reduction     TwoStepColumn.min_cost_le", "Mono", 10, grey)
page.showPage()
page.save()
