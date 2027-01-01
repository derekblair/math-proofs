"""Render the pages in paper.md using Pycairo and local fonts."""
from pathlib import Path
import math
import cairo

WIDTH, HEIGHT = 595.276, 841.89
LEFT, RIGHT = 59, WIDTH - 59
INK, TEAL, GRAY = "172436", "006862", "465972"
SERIF, SANS, MONO = "DejaVu Serif", "Fira Sans", "Fira Mono"


def color(c, hexcode):
    c.set_source_rgb(*(i / 255 for i in bytes.fromhex(hexcode)))


def font(c, face, size, bold=False):
    weight = cairo.FONT_WEIGHT_BOLD if bold else cairo.FONT_WEIGHT_NORMAL
    c.select_font_face(face, cairo.FONT_SLANT_NORMAL, weight)
    c.set_font_size(size)


def line(c, x, y, text, ink=INK, align=0):
    w = c.text_extents(text).x_advance
    pos = x - w * align
    if pos < LEFT - 1 or pos + w > RIGHT + 1:
        raise ValueError(f"outside text bounds at {y}: {text}")
    if any(g.index == 0 for g in c.get_scaled_font().text_to_glyphs(0, 0, text, False)):
        raise ValueError(f"missing glyph: {text}")
    color(c, ink)
    c.move_to(pos, y)
    c.show_text(text)


def rule(c, y, ink=TEAL, width=0.75):
    color(c, ink)
    c.set_line_width(width)
    c.move_to(LEFT, y)
    c.line_to(RIGHT, y)
    c.stroke()


def paragraph(c, y, text, step, x=LEFT, ink=INK):
    row = ""
    for word in text.split():
        more = (row + " " + word).strip()
        if c.text_extents(more).x_advance > RIGHT - x:
            line(c, x, y, row, ink)
            y += step
            row = word
        else:
            row = more
    line(c, x, y, row, ink)
    return y + step


def link(c, y):
    # Edges in the surviving link, numbered as in the graph6 representative.
    rows = (112, 112, 192, 192, 131, 131, 15, 60)
    xy = [(66, 45), (66, 87), (104, 9), (104, 123),
          (142, 45), (142, 87), (12, 66), (196, 66)]
    c.save()
    c.translate(LEFT + 6, y - 6)
    color(c, GRAY)
    c.set_line_width(1.15)
    for i, row in enumerate(rows):
        for j in range(i):
            if row & (1 << j):
                c.move_to(*xy[i])
                c.line_to(*xy[j])
    c.stroke()
    for i, (x, z) in enumerate(xy):
        color(c, {2: "A14321", 3: GRAY, 4: TEAL}[rows[i].bit_count()])
        c.new_path()
        c.arc(x, z, 9, 0, math.tau)
        c.fill()
        font(c, SANS, 9.5, True)
        c.move_to(x - c.text_extents(str(i)).x_advance / 2, z + 3.2)
        color(c, "FFFFFF")
        c.show_text(str(i))
    c.restore()
    x = LEFT + 245
    font(c, SANS, 10.5, True)
    line(c, x, y + 25, "THE SURVIVING LINK", TEAL)
    font(c, SANS, 10.4)
    paragraph(c, y + 44, "High marks 6 and 7 each meet the two low marks 2 and 3. The low marks are nonadjacent. Vertices 0, 1, 4 and 5 are middle marks.", 14, x, GRAY)
    return y + 145


def table(c, y, block):
    rows = [list(map(str.strip, row.strip("|").split("|"))) for row in block.splitlines()]
    offsets = (0, 86, 140, 193, 243, 397) if len(rows[0]) == 6 else (0, 66, 130, 411)
    if len(rows[0]) == 3:
        offsets = (0, 80, 190)
    if rows[0][:2] == ["p", "Size at v"]:
        offsets = (0, 44, 113, 215, 313, 416)
    if rows[0][0] == "Cap eight":
        offsets = (0, 86, 237, 323)
    if rows[0][0] == "Order":
        offsets = (0, 75, 168, 298)
    for i, row in enumerate(rows):
        font(c, SANS, 10, i == 0)
        assert len(row) == len(offsets)
        for j, value in enumerate(row):
            end = LEFT + offsets[j + 1] - 5 if j + 1 < len(row) else RIGHT
            if LEFT + offsets[j] + c.text_extents(value).x_advance > end:
                raise ValueError(f"long cell: {value}")
            line(c, LEFT + offsets[j], y, value, TEAL if i == 0 else INK)
        rule(c, y + 5, TEAL if i == 0 else "C6D7D8", 0.5)
        y += 17
    return y + 6


def page(c, i, text, size, count):
    font(c, SANS, 9, True)
    line(c, LEFT, 39, "MATH PROOFS     /     EXTREMAL GRAPH THEORY", TEAL)
    font(c, MONO, 8.5)
    line(c, RIGHT, 39, "PR 179    ·    01 JAN 2027", GRAY, 1)
    rule(c, 51)
    y = 90
    for block in text.strip().split("\n\n"):
        if block.startswith("# "):
            title_size = 23.5 if i == 1 else 20
            font(c, SERIF, title_size, True)
            while c.text_extents(block[2:]).x_advance > RIGHT - LEFT and title_size > 16:
                title_size -= 0.25
                font(c, SERIF, title_size, True)
            line(c, LEFT, y, block[2:])
            y += 24
        elif block.startswith("## "):
            font(c, SANS, 13, True)
            line(c, LEFT, y, block[3:], TEAL)
            y += 31
        elif block.startswith("### "):
            font(c, SANS, 13, True)
            line(c, LEFT, y + 3, block[4:], TEAL)
            y += 22
        elif block.startswith("> "):
            font(c, SANS, 11.2, True)
            if any(g.index == 0 for g in c.get_scaled_font().text_to_glyphs(0, 0, block, False)):
                font(c, SERIF, 11.2, True)
            color(c, TEAL)
            c.rectangle(LEFT, y - 10, 2.3, 16)
            c.fill()
            line(c, LEFT + 12, y + 2, block[2:], TEAL)
            y += 28
        elif block.startswith("| "):
            y = table(c, y, block)
        elif block == "<!-- paired-link -->":
            y = link(c, y)
        elif block.startswith("[1]"):
            font(c, SANS, 9.5)
            for ref in block.splitlines():
                y = paragraph(c, y, ref, 12, ink=GRAY) + 1
        else:
            font(c, SERIF, size)
            y = paragraph(c, y, block, size * 1.39) + 8
    rule(c, 787, "9EB9BA")
    font(c, SANS, 9, True)
    line(c, LEFT, 805, "ERDŐS #151     /     CLIQUE TRANSVERSALS AT H = 13", GRAY)
    font(c, MONO, 9)
    line(c, RIGHT, 805, f"{i:02}   /   {count:02}", TEAL, 1)
    return y - 8


def render():
    pages = Path("paper.md").read_text(encoding="utf-8").split("\n---\n")
    pdf = cairo.PDFSurface("paper.pdf", WIDTH, HEIGHT)
    pdf.set_metadata(cairo.PDF_METADATA_TITLE, "Erdős #151 at H = 13 — K₄-free graphs and a local condition on four-cliques")
    pdf.set_metadata(cairo.PDF_METADATA_AUTHOR, "Math Proofs project")
    for field in (cairo.PDF_METADATA_CREATE_DATE, cairo.PDF_METADATA_MOD_DATE):
        pdf.set_metadata(field, "2027-01-01T00:00:00Z")
    for i, text in enumerate(pages, 1):
        for tenth in range(114, 89, -1):
            size = tenth / 10
            scratch = cairo.RecordingSurface(cairo.CONTENT_COLOR_ALPHA, (0, 0, WIDTH, HEIGHT))
            bottom = page(cairo.Context(scratch), i, text, size, len(pages))
            if bottom < 775:
                break
        else:
            raise ValueError(f"page {i} overflows")
        print(f"page {i}, body {size:g} pt, bottom {bottom:.1f} pt")
        c = cairo.Context(pdf)
        c.set_source_surface(scratch)
        c.paint()
        c.show_page()
    pdf.finish()


if __name__ == "__main__":
    render()
