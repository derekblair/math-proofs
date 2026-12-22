"""Render the accompanying manuscript with pycairo and DejaVu fonts."""
from math import cos, sin, tau
from pathlib import Path
from sys import argv

import cairo

HERE = Path(__file__).resolve().parent
W, H, M = 612, 792, 62
SPAN = W - 2*M
INK, SOFT, TEAL, PALE = '142333', '425367', '016660', 'EDF6F5'
SERIF, SANS = 'DejaVu Serif', 'DejaVu Sans'


def color(s):
    return tuple(int(s[i:i+2], 16)/255 for i in (0, 2, 4))


class Page:
    def __init__(self, surface, number):
        self.c = cairo.Context(surface)
        self.number = number
        self.y = 75
        self.text(M, 40, 'STRONG CLIQUES IN C₁₀-FREE GRAPHS', 8.5, TEAL, SANS, bold=True)
        self.text(W-M, 40, 'MATH PROOFS   /   15 DEC 2026', 8, SOFT, SANS, right=True)
        self.line(M, 51, W-M, 51, TEAL)
        self.line(M, H-49, W-M, H-49, 'BCC9CA')
        self.text(M, H-31, 'Graph theory    /    Manuscript and verification notes', 8.5, SOFT, SANS)
        self.text(W-M, H-31, str(number), 9, TEAL, SANS, right=True, bold=True)

    def font(self, face, size, bold=False):
        self.c.select_font_face(face, cairo.FONT_SLANT_NORMAL,
                                cairo.FONT_WEIGHT_BOLD if bold else cairo.FONT_WEIGHT_NORMAL)
        self.c.set_font_size(size)

    def text(self, x, y, s, size, ink=INK, face=SERIF, *, bold=False, right=False, center=False):
        self.font(face, size, bold)
        self.c.set_source_rgb(*color(ink))
        width = self.c.text_extents(s).x_advance
        x -= width if right else width/2 if center else 0
        if x < M-1 or x+width > W-M+1:
            raise ValueError((self.number, x, width, s))
        self.c.move_to(x, y)
        self.c.show_text(s)

    def line(self, x, y, u, v, ink=SOFT, width=.65):
        self.c.set_source_rgb(*color(ink))
        self.c.set_line_width(width)
        self.c.move_to(x,y)
        self.c.line_to(u,v)
        self.c.stroke()

    def body(self, s):
        size = 10.45
        self.font(SERIF, size)
        line = ''
        for word in s.split():
            trial = (line+' '+word).strip()
            if self.c.text_extents(trial).x_advance > SPAN:
                self.text(M,self.y,line,size)
                self.y += 14.9
                line = word
            else:
                line = trial
        self.text(M,self.y,line,size)
        self.y += 23.9

    def table(self, block):
        data = [[x.strip() for x in line.strip('|').split('|')] for line in block.splitlines()
                if not line.startswith('|-')]
        lengths = [max(len(s) for s in column) for column in zip(*data)]
        widths = [n+3 for n in lengths]
        self.y -= 6
        for r, row in enumerate(data):
            x = M
            self.c.set_source_rgb(*color(TEAL if not r else PALE if r%2 else 'F5F7F8'))
            self.c.rectangle(M,self.y-10,SPAN,21)
            self.c.fill()
            for a, unit in zip(row,widths):
                w = unit*SPAN/sum(widths)
                self.text(x+w/2,self.y+4,a,9.2,'FFFFFF' if not r else INK,SANS,
                          center=True,bold=not r)
                x += w
            self.y += 21
        self.y += 13

    def figure(self):
        y = self.y + 37
        for j, r in enumerate([7,6,5,4]):
            x = M + (j+0.5)*SPAN/4
            core = [(x+30*sin(tau*i/7), y-30*cos(tau*i/7)) for i in range(7)]
            for i, a in enumerate(core):
                for b in core[:i]:
                    self.line(*a,*b,'ABBCC2',.42)
            p, q = (x-8, y+50), (x+8,y+50)
            for i, a in enumerate(core):
                self.line(*a,*(p if i<r else q),TEAL,.85)
            self.line(*p,*q,INK,1.9)
            for a in core+[p,q]:
                self.c.set_source_rgb(*color(INK if a in (p,q) else TEAL))
                self.c.arc(*a,2.45,0,tau)
                self.c.fill()
            self.text(x,y+68,f'{r}  +  {7-r}',9,INK,SANS,bold=True,center=True)
        self.y += 125

    def paragraph(self, block):
        if block.startswith('# '):
            self.text(M,self.y+10,block[2:],21,INK,SERIF,bold=True)
            self.y += 37
        elif block.startswith('## '):
            self.text(M,self.y+6,block[3:],16.5,INK,SERIF,bold=True)
            self.y += 30
        elif block.startswith('### '):
            self.text(M,self.y+3,block[4:],11,TEAL,SANS,bold=True)
            self.y += 22
        elif block.startswith('> '):
            self.text(W/2,self.y,block[2:],11.3,TEAL,SERIF,center=True)
            self.y += 24
        elif block.startswith('|'):
            self.table(block)
        elif block == '<!-- fans -->':
            self.figure()
        else:
            self.body(block)
        if self.y > H-41:
            raise ValueError((self.number, self.y, block))


def render(source, output):
    doc = cairo.PDFSurface(str(output), W, H)
    doc.set_metadata(cairo.PDF_METADATA_TITLE,'Strong cliques in C10-free graphs')
    doc.set_metadata(cairo.PDF_METADATA_AUTHOR,'Math Proofs project')
    for field in [cairo.PDF_METADATA_CREATE_DATE, cairo.PDF_METADATA_MOD_DATE]:
        doc.set_metadata(field,'2026-12-15T00:00:00Z')
    for i, content in enumerate(source.strip().split('\n---\n'),1):
        page = Page(doc,i)
        for block in content.strip().split('\n\n'):
            page.paragraph(block.strip())
        print(f'Page {i} ends at {page.y:.1f}')
        doc.show_page()
    doc.finish()


if __name__ == '__main__':
    render((HERE/'paper.md').read_text(encoding='utf-8'), argv[1] if len(argv)>1 else HERE/'paper.pdf')
