"""Check the manuscript, numbered statements, cross-references and theorem names."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / ".build/en"
BASENAME = "flatness-order"
EXPECTED = (
    "main dictionary L2 cut ideal jetbound cone damp division available price cost basic".split(),
    "thm:all lem:max lem:cost lem:expose prop:jets lem:proj lem:real".split(),
)


def check():
    log = (BUILD / f"{BASENAME}.log").read_text(errors="replace")
    errors = re.findall(r"^.*(?:Warning:|Overfull|Missing character|^!).*$", log, re.M)
    if errors:
        raise ValueError("\n".join(errors))
    aux = (BUILD / f"{BASENAME}.aux").read_text()
    for group in EXPECTED:
        for i, name in enumerate(group, 1):
            matches = re.findall(r"\\newlabel\{" + name + r"\}\{\{(\d+)\}", aux)
            if matches != [str(i)]:
                raise ValueError(f"{name} should be {i}, got {matches}")
    citations = {s for block in re.findall(r"\\citation\{([^}]+)\}", aux) for s in block.split(",")}
    keys = set(re.findall(r"\\bibcite\{([^}]+)\}", aux))
    if citations != keys:
        raise ValueError(f"Citation mismatch: {citations ^ keys}")
    pdf = ROOT / "paper" / f"{BASENAME}.pdf"
    if pdf.read_bytes() != (BUILD / pdf.name).read_bytes():
        raise ValueError(f"Outdated PDF: {pdf.name}")
    content = subprocess.check_output(["pdftotext", "-layout", pdf, "-"]).decode()
    pages = content.rstrip().split("\f")
    if "??" in content or "\ufffd" in content or any(not p.strip() for p in pages):
        raise ValueError(f"Check references and glyphs in {pdf.name}")
    checks = (ROOT / "scripts/Audit.lean").read_text()
    for name in ("Flatness.LRR.rank", "Flatness.LRR.constants", "Flatness.LRR.growth",
                 "Flatness.local_data"):
        if name not in "".join(content.split()) or f"#check {name}\n" not in checks:
            raise ValueError(f"Missing theorem in paper or audit: {name}")
    print(f"{pdf.name}: {len(pages)} pages, 13 equation numbers, 7 statements, "
          f"{len(keys)} references.")


if __name__ == "__main__":
    check()
