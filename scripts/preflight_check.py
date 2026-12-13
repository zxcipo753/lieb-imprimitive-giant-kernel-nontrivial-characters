#!/usr/bin/env python3
"""Preflight consistency and scrub checks for the manuscript and metadata."""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BYLINE = (
    r"\author{Qian Peng\thanks{Corresponding author. "
    r"\href{mailto:qianpeng@student.unimelb.edu.au}{qianpeng@student.unimelb.edu.au}.}"
    r" \and Peiwei Wu}"
)
DISCLOSURE = (
    "Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical "
    "framework and proof strategy, and take responsibility for the content of the paper. "
    "An AI assistant (Antigravity) contributed to proof exploration, verification scripting, "
    "Lean 4 formalization, and manuscript drafting."
)
AUTHORS = (
    ("Peng", "Qian", "0009-0009-2486-2485"),
    ("Wu", "Peiwei", "0009-0008-3096-1669"),
)

FORBIDDEN = re.compile(
    r"co[d]ex|open[a]i|g[p]t|a[s]tra|st[r]ike|63f[a]st|63m[a]x|pre[_]referee|"
    r"/U[s]ers/|independent resear[c]her|lieb_g2_|lieb_gaps23_|DECISION\.md|FAILURE_MEMO",
    re.IGNORECASE,
)
NO_PDF_IDENTIFIERS = re.compile(
    r"orcid|000[09]-\d{4}-|\bv\d+\.\d+\.\d+|\b(?:release|version)\s+\d+|\b(?:first|second|third|expanded) edition",
    re.IGNORECASE,
)
NON_ASCII_CJK = re.compile(r"[\u4e00-\u9fff]")


def fail(msg):
    raise SystemExit(f"PREFLIGHT FAIL: {msg}")


def check_tex_files():
    tex_files = sorted(ROOT.glob("*.tex"))
    if not tex_files:
        fail("No .tex files found")
    main_text = (ROOT / "main.tex").read_text(encoding="utf-8")
    if BYLINE not in main_text:
        fail("Exact author byline missing from main.tex")
    if r"\date{December 13, 2026}" not in main_text:
        fail("Exact plain date missing from main.tex")
    if DISCLOSURE not in main_text:
        fail("Exact verbatim AI disclosure missing from main.tex")
    if "pdfauthor={Qian Peng and Peiwei Wu}" not in main_text:
        fail("pdfauthor mismatch in main.tex")

    for p in tex_files:
        txt = p.read_text(encoding="utf-8")
        m = FORBIDDEN.search(txt)
        if m:
            fail(f"Forbidden token {m.group(0)!r} in {p.name}")
        m2 = NO_PDF_IDENTIFIERS.search(txt)
        if m2:
            fail(f"Disallowed PDF identifier/version token {m2.group(0)!r} in {p.name}")
        m3 = NON_ASCII_CJK.search(txt)
        if m3:
            fail(f"Stray CJK character in {p.name}")


def check_metadata():
    zenodo = json.loads((ROOT / ".zenodo.json").read_text(encoding="utf-8"))
    cff = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    lic = (ROOT / "LICENSE").read_text(encoding="utf-8")

    for name, txt in [(".zenodo.json", json.dumps(zenodo)), ("CITATION.cff", cff), ("README.md", readme), ("LICENSE", lic)]:
        m = FORBIDDEN.search(txt)
        if m:
            fail(f"Forbidden token {m.group(0)!r} in {name}")
        if NON_ASCII_CJK.search(txt):
            fail(f"Stray CJK character in {name}")

    creators = [(c["name"], c["orcid"], c["affiliations"]) for c in zenodo["creators"]]
    expected = [(f"{f}, {g}", o, []) for f, g, o in AUTHORS]
    if creators != expected:
        fail(f"Zenodo creators mismatch: {creators} != {expected}")
    if zenodo["publication_date"] != "2026-12-13":
        fail("Zenodo publication_date mismatch")
    if "affiliation" in cff.lower():
        fail("Unexpected affiliation field in CITATION.cff")
    if DISCLOSURE not in readme:
        fail("Verbatim AI disclosure missing from README.md")
    if "Copyright (c) 2026 Qian Peng and Peiwei Wu" not in lic:
        fail("LICENSE copyright order mismatch")
    if readme.splitlines()[0] != "# " + zenodo["title"]:
        fail("README title does not match .zenodo.json title")


def check_pdf_text():
    pdf_path = ROOT / "main.pdf"
    if not pdf_path.exists():
        fail("main.pdf not found")
    try:
        import pypdfium2
    except ImportError:
        return "pypdfium2_unavailable"
    doc = pypdfium2.PdfDocument(str(pdf_path))
    try:
        meta = doc.get_metadata_dict()
        if meta.get("Author") != "Qian Peng and Peiwei Wu":
            fail(f"PDF Author metadata mismatch: {meta.get('Author')!r}")
        for idx in range(len(doc)):
            page = doc[idx]
            tp = page.get_textpage()
            try:
                body = " ".join(tp.get_text_bounded().split())
                if not body:
                    fail(f"Empty PDF page {idx+1}")
                m = FORBIDDEN.search(body)
                if m:
                    fail(f"Forbidden token {m.group(0)!r} on PDF page {idx+1}")
                m2 = NO_PDF_IDENTIFIERS.search(body)
                if m2:
                    fail(f"Disallowed PDF identifier {m2.group(0)!r} on PDF page {idx+1}")
                if re.search(r"[\w.+-]+@[\w.-]+\.\w+", body):
                    if idx != 0 or body.count("@") != 1:
                        fail(f"Unexpected email on PDF page {idx+1}")
            finally:
                tp.close()
                page.close()
        return f"pdf_pages={len(doc)}"
    finally:
        doc.close()


def main():
    check_tex_files()
    check_metadata()
    pdf_status = check_pdf_text() if "--pdf" in sys.argv else "skipped"
    print(json.dumps({"status": "PASS", "pdf": pdf_status}, sort_keys=True))


if __name__ == "__main__":
    main()
