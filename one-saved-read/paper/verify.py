"""Check the assembled PDF directly, before writing or comparing it."""

from io import BytesIO

from pypdf import PdfReader

from layout import BYLINE, FILE, H, MODULES, PAGES, REPO, ROOT, STYLE, SUBTITLE, TITLE, W
from measurements import summary
from references import SOURCES


def verify(data):
    reader = PdfReader(BytesIO(data), strict=True)
    if (len(reader.pages) != 34 or len(PAGES) != 34 or len(reader.outline) != 34 or
            reader.metadata.title != TITLE + ". " + SUBTITLE or reader.metadata.author != BYLINE):
        raise ValueError("page count, outline or byline changed")
    page_ids = {p.indirect_reference.idnum for p in reader.pages}
    references = {ref[-1] for ref in SOURCES}
    seen, fonts = set(), set()
    links = 0
    samples = {
        1: [BYLINE],
        4: ["n ≤ k b"],
        20: ["12,840 / 5,293,380"],
        24: ["2,147,483,648"],
        26: ["525,625 of 525,625", "531,441", "Equal counts, different order"],
        31: ["lean --run Replay.lean --example", "1,145", "6,452"],
    }
    rows, ratio = summary()
    samples[7] = [cell for row in rows for cell in row] + [ratio]
    for i, (page, bookmark, (_, title, modules, _)) in enumerate(
            zip(reader.pages, reader.outline, PAGES, strict=True), 1):
        if (reader.get_destination_page_number(bookmark) != i-1 or bookmark.title != title or
                list(page.mediabox) != [0, 0, W, H]):
            raise ValueError(f"page geometry or bookmark at {i}")
        text = page.extract_text()
        if not text.strip() or "\x00" in text or "\ufffd" in text:
            raise ValueError(f"unreadable text at {i}")
        for phrase in samples.get(i, []):
            if phrase not in text:
                raise ValueError(f"extraction lost {phrase!r} at {i}")
        for ref in page["/Resources"]["/Font"].values():
            font = ref.get_object()
            if "/ToUnicode" not in font or "/FontFile2" not in font["/FontDescriptor"]:
                raise ValueError(f"font with no mapping or font data at {i}")
            fonts.add(str(font["/BaseFont"]))
        targets = {FILE + MODULES[m] for m in modules}
        for m in modules:
            if not (ROOT / MODULES[m]).is_file():
                raise ValueError(f"source file missing for {m}")
        for ref in page.get("/Annots", []):
            annotation = ref.get_object()
            links += 1
            x0, y0, x1, y1 = annotation["/Rect"]
            if annotation["/Subtype"] != "/Link" or not (0 <= x0 < x1 <= W and 0 <= y0 < y1 <= H):
                raise ValueError(f"unexpected annotation at {i}")
            if "/Dest" in annotation:
                if annotation["/Dest"][0].idnum not in page_ids:
                    raise ValueError(f"missing internal destination at {i}")
                continue
            action = annotation["/A"]
            uri = action["/URI"]
            if action["/S"] != "/URI" or uri not in targets | references | {REPO}:
                raise ValueError(f"unexpected link at {i}: {uri}")
            seen.add(uri)
            targets.discard(uri)
        if targets:
            raise ValueError(f"missing module links at {i}: {targets}")
    if references - seen or len(fonts) != len(STYLE):
        raise ValueError("missing references or fonts")
    print(f"PASS 34 pages and bookmarks, {links} links, {len(references)} references, "
          f"{len(fonts)} embedded fonts, sample text and Table 1")
