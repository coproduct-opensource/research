"""Page and type settings for One saved read. All coordinates are in points."""

from dataclasses import dataclass
from io import BytesIO
from pathlib import Path
from xml.sax.saxutils import escape
import math
import os
import re

from reportlab.lib.colors import HexColor
from reportlab.lib.enums import TA_LEFT, TA_CENTER, TA_RIGHT
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
REPO = "https://github.com/coproduct-opensource/research"
FILE = REPO + "/blob/main/one-saved-read/"
PAGES = []
MODULES = {Path(p).stem: p for p in (ROOT / "claims/modules").read_text().splitlines()}
LINKS = {}
TITLE = "One saved read"
SUBTITLE = "Finite audits, two views and the cost of proving origin"
BYLINE = "Brandon Crisp, Coproduct Research"
os.environ["SOURCE_DATE_EPOCH"] = "1797984000"

W, H, X = 612, 792, 74
B = W - 2*X
TOP, LIMIT = 77, 718
INK, SEA, RUST = "#182C36", "#00665E", "#A54020"
SUB, HAIR, LIGHT = "#435B65", "#AABFBC", "#DFE8E5"
GREY, PAPER = "#EDF4F2", "#FFFFFF"
STYLE = {
    "Text": "source-serif/SourceSerif4-Regular",
    "Em": "source-serif/SourceSerif4-It",
    "Strong": "source-serif/SourceSerif4-Semibold",
    "Sans": "source-sans/SourceSans3-Regular",
    "Label": "source-sans/SourceSans3-Semibold",
    "Code": "source-code-pro/SourceCodePro-Regular",
    "Math": "noto-sans-math/NotoSansMath-Regular",
}
for name, fname in STYLE.items():
    pdfmetrics.registerFont(TTFont(name, str(HERE / "fonts" / (fname + ".ttf"))))
for name in STYLE:
    pdfmetrics.registerFontFamily(name, normal=name, bold=name, italic=name, boldItalic=name)
pdfmetrics.registerFontFamily("Text", normal="Text", bold="Strong", italic="Em", boldItalic="Strong")
pdfmetrics.registerFontFamily("Sans", normal="Sans", bold="Label", italic="Sans", boldItalic="Label")


def length(s, face, size):
    return pdfmetrics.stringWidth(s, face, size)


def link(c, target, x, y, width, h):
    area = x, H-y-h, x+width, H-y
    if target.startswith("#"):
        c.linkRect("", target[1:], area, relative=0, thickness=0)
    else:
        c.linkURL(target, area, relative=0, thickness=0)


def require(s, face):
    support = pdfmetrics.getFont(face).face.charToGlyph
    bad = {ch for ch in s if ch not in "\r\n" and not support.get(ord(ch))}
    if bad:
        raise ValueError(f"{face} lacks {bad!r} in {s!r}")


def put(c, x, y, s, face="Sans", size=11, color=INK, align="l", url=None):
    """Place a baseline measured from the upper left."""
    require(s, face)
    width = length(s, face, size)
    x -= {"l": 0, "c": width/2, "r": width}[align]
    if x < X-1 or x+width > W-X+1:
        raise ValueError(f"outside the measure at {x}, {x+width}: {s}")
    c.setFont(face, size)
    c.setFillColor(HexColor(color))
    c.drawString(x, H-y, s)
    if url:
        link(c, url, x, y-size, width, size+3)
    return width


def line(c, x1, y1, x2, y2, color=HAIR, weight=.7, dotted=False):
    c.saveState()
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(weight)
    if dotted:
        c.setDash(3, 3)
    c.line(x1, H-y1, x2, H-y2)
    c.restoreState()


def disk(c, x, y, r, color, edge=None):
    c.saveState()
    c.setFillColor(HexColor(color))
    if edge:
        c.setStrokeColor(HexColor(edge))
        c.setLineWidth(1)
    c.circle(x, H-y, r, fill=1, stroke=int(bool(edge)))
    c.restoreState()


def arrow(c, x1, y1, x2, y2, color=SEA, weight=1, dotted=False):
    line(c, x1, y1, x2, y2, color, weight, dotted)
    theta = math.atan2(y2-y1, x2-x1)
    for a in (theta+.48, theta-.48):
        line(c, x2-5*math.cos(a), y2-5*math.sin(a), x2, y2, color, weight)


def styled(text):
    # Inline references point at entries in the bibliography.
    s = escape(text)
    s = re.sub(r"`([^`]+)`", r'<font name="Code" size="10">\1</font>', s)
    s = re.sub(r"\*\*([^*]+)\*\*", r"<b>\1</b>", s)
    s = re.sub(r"\*([^*]+)\*", r"<i>\1</i>", s)
    s = re.sub(r"_\{([^{}]+)\}", r"<sub>\1</sub>", s)
    s = re.sub(r"\^\{([^{}]+)\}", r"<super>\1</super>", s)
    s = re.sub(r"([∃∀∈∉≡⇔⇒⟹⟺↔∧∨⊆⊂⊥⊤∅∘↦≅⟨⟩∣≔∪∩⊗⊕∼ℕℒ]+)",
               r'<font name="Math">\1</font>', s)
    def citation(m):
        nums = m[1].split(", ")
        if any(num not in LINKS for num in nums):
            raise ValueError("undefined reference " + m[0])
        return '[' + ', '.join(f'<a href="#ref{n}" color="{SEA}">{n}</a>' for n in nums) + ']'
    s = re.sub(r"\[(\d+(?:, \d+)*)\]", citation, s)
    return s


def paragraph(s, width=B, face="Text", size=11.5, lead=15.8, color=INK, align=TA_LEFT):
    style = ParagraphStyle("body", fontName=face, fontSize=size, textColor=HexColor(color),
                           leading=lead, alignment=align, splitLongWords=0, spaceShrinkage=0,
                           spaceBefore=0, spaceAfter=0)
    block = Paragraph(styled(s), style)
    for frag in block.frags:
        require(frag.text, frag.fontName)
    _, h = block.wrap(width, 10000)
    for item in block.blPara.lines:
        room = item[0] if isinstance(item, tuple) else item.extraSpace
        if room < -0.1:
            raise ValueError(f"line too long by {-room:.1f}pt in {s}")
    return block, h


@dataclass
class Block:
    height: float
    draw: object
    gap: float
    stretch: float


def prose(s, face="Text", size=11.5, leading=15.8, gap=7.3,
          stretch=1, color=INK, align=TA_LEFT, indent=0):
    par, h = paragraph(s, B-indent, face, size, leading, color, align)
    return Block(h, lambda c,y: par.drawOn(c, X+indent, H-y-h), gap, stretch)


def h(s):
    return prose(s, "Label", 14, 16.6, 11.5, 1.45, SEA)


def theorem(s, body):
    label, heading = s.split("    ", 1)
    caption = prose(label + "   ·   " + heading, "Label", 13.1, 16.1, color=SEA)
    text = prose(body, "Text", 11.75, 16.1, indent=14)

    def draw(c, y):
        caption.draw(c, y)
        t = y + caption.height + 5
        line(c, X, t+2, X, t+text.height-1, SEA, 1.45)
        text.draw(c, t)
    return Block(caption.height+5+text.height, draw, 11.5, 1.45)


def eq(s, size=13):
    return prose(s, "Text", size, size+5.5, 8, .8, INK, TA_CENTER)


def caption(s):
    return prose(s, "Sans", 10.5, 13.4, 6, .45, SUB)


def figure(height, painter, gap=12):
    return Block(height, painter, gap, 1.5)


def table(head, rows, widths, align="", size=10.75, pad=4):
    if sum(widths) != B or len(head) != len(widths):
        raise ValueError(f"table needs {B}pt and {len(head)} columns")
    cols = [X+sum(widths[:i]) for i in range(len(head))]
    cells, offset = [], 0
    for i,row in enumerate([head]+rows):
        assert len(row) == len(head)
        built = []
        for j, s in enumerate(row):
            mode = align[j] if align else "l"
            margin = 4 if j == 0 or j == len(head)-1 else 8
            w = widths[j] - margin
            a = {"l":TA_LEFT, "r":TA_RIGHT, "c":TA_CENTER}[mode]
            text, high = paragraph(s, w, "Label" if i == 0 else "Sans", size,
                                   size+2.7, SEA if i == 0 else INK, a)
            built.append((text,cols[j]+(4 if j else 0),high))
        height = max(cell[2] for cell in built)+pad*2
        cells.append((built,offset,height))
        offset += height

    def draw(c, y):
        line(c,X,y,W-X,y,HAIR,.7)
        for i,(parts,pos,height) in enumerate(cells):
            for par,x,ph in parts:
                par.drawOn(c,x,H-y-pos-pad-ph)
            shade = SEA if i == 0 else HAIR if i+1 == len(cells) else LIGHT
            line(c,X,y+pos+height,W-X,y+pos+height,shade,.75)
    return Block(offset, draw, 12, 1.2)


def code(rows, size=9.7):
    def draw(c,y):
        line(c,X,y,X,y+len(rows)*(size+4.2),SEA,1.3)
        for i, row in enumerate(rows):
            put(c,X+13,y+size+i*(size+4.2),row,"Code",size,INK)
    return Block(len(rows)*(size+4.2),draw,10,1)


def page(section, title, sources, *blocks):
    PAGES.append((section,title,sources.split(),blocks))


def footer(c, n, sources):
    y = 752
    line(c,X,732,W-X,732)
    x = X
    if sources:
        x += put(c,x,y,"Lean", "Label",9.1,SEA)+10
        for i,name in enumerate(sources):
            if i:
                x += put(c,x,y,"·","Sans",9.5,SUB)+5
            x += put(c,x,y,name,"Sans",9.45,SUB,url=FILE+MODULES[name])+5
        if x > W-X-22:
            raise ValueError(f"oversize footer on {n}")
    else:
        put(c,x,y,"Coproduct Research","Label",9.6,SUB,url=REPO)
    put(c,W-X,y,str(n),"Label",11.2,INK,"r")


def render(draft=False):
    target = BytesIO()
    c = Canvas(target, pagesize=(W,H), bottomup=1, pageCompression=0,
               invariant=1, initialFontName="Text", pdfVersion=(1,5), lang="en-US")
    c.setTitle(TITLE + ". " + SUBTITLE)
    c.setAuthor(BYLINE)
    c.setSubject("Finite disclosure bounds, elementary topoi and origin tests")
    c.setCreator("Coproduct Research")
    c.setKeywords("audits, finite topoi, disclosure, provenance, Lean, program synthesis")
    c.showOutline()
    overflow = []
    for n,(section,title,sources,blocks) in enumerate(PAGES,1):
        anchor = "page"+str(n)
        c.bookmarkPage(anchor)
        c.addOutlineEntry(title,anchor)
        if n == 1:
            y = 42
        else:
            put(c,X,41,TITLE,"Label",10.8,INK,url="#page1")
            put(c,W-X,41,section,"Label",10,SEA,"r")
            line(c,X,53,W-X,53)
            face = 26
            while length(title,"Strong",face) > B and face > 22:
                face -= .25
            put(c,X,TOP+17,title,"Strong",face)
            y = TOP+36
        available = LIMIT-y
        total = sum(b.height+(b.gap if i else 0) for i,b in enumerate(blocks))
        weights = sum(b.stretch for b in blocks[1:]) or 1
        step = min(3.25,max(0,(available-total)/weights))
        for i,b in enumerate(blocks):
            if i:
                y += b.gap + b.stretch*step
            b.draw(c, y)
            y += b.height
        if y > LIMIT+.1:
            overflow.append((n,round(y-LIMIT,1)))
        print(f"{n:2}  {LIMIT-y:6.1f} pt  {title}")
        footer(c,n,sources)
        c.showPage()
    if overflow and not draft:
        raise ValueError(f"overflowing pages {overflow}")
    c.save()
    return target.getvalue()
