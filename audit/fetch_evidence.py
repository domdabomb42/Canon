"""Fetch authoritative audit evidence into audit/ only; production caches are untouched."""
import hashlib
import json
from pathlib import Path
from datetime import datetime, timezone
import requests

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "audit/sources"
OUT.mkdir(parents=True, exist_ok=True)
canons = {int(c["id"]): c for c in json.loads((ROOT / "data/processed/corpus.json").read_text(encoding="utf-8"))["canons"]}
existing = {s["url"]: s for s in json.loads((ROOT / "data/processed/sources.json").read_text(encoding="utf-8"))}
urls = set()
for n in [97, 288, 295, 579, 699, 721, 868, 1116, 1336, 1673]:
    for lang in ["latin", "english"]:
        urls.add(canons[n][lang]["url"])
instruments = {
    "competentias_2022_en": "https://www.vatican.va/content/francesco/en/motu_proprio/documents/20220211-motu-proprio-assegnare-alcune-competenze.html",
    "competentias_2022_la": "https://www.vatican.va/content/francesco/la/motu_proprio/documents/20220211-motu-proprio-assegnare-alcune-competenze.html",
    "expedit_2023": "https://www.vatican.va/content/francesco/en/motu_proprio/documents/20230402-motu-proprio-expedit-ut-iura.html",
    "recognitum_2022": "https://www.vatican.va/content/francesco/la/motu_proprio/documents/20220426-motu-proprio-recognitum-librum-vi.html",
    "prelatures_2023": "https://www.vatican.va/content/francesco/it/motu_proprio/documents/20230808-motu-proprio-prelature-personali.html",
    "communis_2019": "https://www.vatican.va/content/francesco/en/motu_proprio/documents/papa-francesco-motu-proprio-20190319_communis-vita.html",
    "concordia_2016": "https://www.vatican.va/content/francesco/la/apost_letters/documents/papa-francesco-lettera-ap_20160531_de-concordia-inter-codices.html",
    "authenticum_2020": "https://www.vatican.va/content/francesco/en/motu_proprio/documents/papa-francesco-motu-proprio-20201101_authenticum-charismatis.html",
    "aas_1983": "https://www.vatican.va/archive/aas/documents/AAS-75-1983-II-ocr.pdf",
}
urls.update(instruments.values())
names = {v: k for k, v in instruments.items()}
manifest = []
for url in sorted(urls):
    suffix = ".pdf" if url.endswith(".pdf") else ".html"
    name = names.get(url, hashlib.sha256(url.encode()).hexdigest()[:16]) + suffix
    path = OUT / name
    if not path.exists():
        response = requests.get(url, timeout=60)
        response.raise_for_status()
        path.write_bytes(response.content)
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    manifest.append({"url": url, "path": path.relative_to(ROOT).as_posix(), "sha256": digest,
                     "matches_production_cache": digest == existing[url]["sha256"] if url in existing else None,
                     "audit_date": "2026-12-10"})
    print(name, flush=True)
(ROOT / "audit/source_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

import pdfplumber
with pdfplumber.open(OUT / "aas_1983.pdf") as pdf:
    page = pdf.pages[163]
    (ROOT / "audit/aas_1983_page_133.txt").write_text(page.extract_text(), encoding="utf-8")
    page.to_image(resolution=130).save(ROOT / "audit/aas_1983_page_133.png")
print("PDF page 133 (zero-based PDF page 163) rendered", flush=True)
