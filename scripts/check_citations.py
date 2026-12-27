"""Check attribution against the compiled index and the public BibTeX entries."""
from contextlib import closing
from argparse import Namespace

from citations import ROOT, catalogue, references
from math_search import INDEX, dispatch, ensure_current, get, open_index, search


def check():
    ensure_current(INDEX)
    data = catalogue()
    works = data["works"]
    bib = (ROOT / "science/DufetelleMath.bib").read_text(encoding="utf-8")
    for work in works.values():
        key = work["bibtex_key"]
        marker = "{" + key + ","
        if bib.count(marker) != 1 or work["doi"] not in bib.split(marker)[1].split("\n}")[0]:
            raise ValueError(f"Missing or inconsistent BibTeX record for {key}")
    with closing(open_index(INDEX)) as db:
        for name, link in data["results"].items():
            declaration = get(db, name)
            if declaration["kind"] != "theorem" or works[link["work"]]["type"] != "Preprint":
                raise ValueError(f"Unexpected reference for {name}")
            key = declaration["scientific_id"] or name
            result = dispatch(Namespace(command="cite", name=key, index=INDEX))
            if result["name"] != name or result["research"]["doi"] != works[link["work"]]["doi"]:
                raise ValueError(f"Wrong citation for {key}")
        for key, work, locator in [
            ("dfm.calibration.cir-first-weak", "cir", "Theorem 1(i)"),
            ("dfm.calibration.strong-v5", "lsv", "Corollary 1"),
        ]:
            refs = search(db, key, None, 1)[0]["citation_dois"]
            if refs.get("research") != works[work]["doi"] or refs.get("locator") != locator:
                raise ValueError(f"Wrong search citation for {key}")
        general = search(db, "dfm.analysis.discrete-gronwall", None, 1)[0]
        if general["citation_dois"] != {"software": works["software"]["doi"]}:
            raise ValueError("Unexpected paper attribution for a general inequality")
    if "software" in references("", "FixedPointTheorems.brouwer"):
        raise ValueError("Third-party attribution lost")
    print(f"Checked {len(data['results'])} theorem links and {len(works)} citation records.")


if __name__ == "__main__":
    check()
