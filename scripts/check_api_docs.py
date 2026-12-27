#!/usr/bin/env python3
"""Check generated doc-gen4 output for the DufetelleMath library."""

import argparse
from html.parser import HTMLParser
import json
import posixpath
from pathlib import Path
from urllib.parse import unquote, urlsplit
import sqlite3


from library_inventory import read_declaration_renames

ROOT = Path(__file__).resolve().parents[1]
FOUNDATION = "Foundations.MeasureTheory.PowerIntegrability"
G0 = "LSV.Classical.OriginalCalibratedWeakExistence"
G0_ENTRY = "LSV.MainTheorems.CalibratedWeakExistence"
GUIDE = "LSV.Guide"
GUIDE_DESTINATIONS = {
    G0_ENTRY,
    "Foundations.Analysis", "Foundations.MeasureTheory", "Foundations.Probability",
    "LSV.Analysis.WholeSpaceRegularity", "LSV.Calibration.ConditioningAndFlux",
    "LSV.Scalar.TargetDiffusion", "LSV.Periodic.WeakExistence", "LSV.Time.EntropyAndCompactness",
    "Examples.ConstantCoefficients", "Examples.VariableLocalVariance",
    "Examples.ReusableResults", "Examples.PeriodicCurve",
}


class Page(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.anchors = set()
        self.links = set()
        self.feed(path.read_text(encoding="utf-8"))

    def handle_starttag(self, tag, attrs):
        flags = dict(attrs)
        if "id" in flags:
            self.anchors.add(flags["id"])
        if tag == "a" and flags.get("href"):
            self.links.add(flags["href"])


def module_file(name):
    return Path(*name.split(".")).with_suffix(".html")


def check_navigation(root, modules):
    """Validate local navigation originating in the project's generated pages."""
    pages = {module_file(module).as_posix() for module in modules}
    links = set()
    anchors = {}
    for location in sorted(pages):
        page = Page(root / location)
        anchors[location] = page.anchors
        for href in page.links:
            target = urlsplit(href)
            if target.scheme or target.netloc:
                continue
            path = unquote(target.path)
            if path:
                relative = path.lstrip("/") if path.startswith("/") else posixpath.join(
                    posixpath.dirname(location), path)
                destination = posixpath.normpath(relative)
                if path.endswith("/"):
                    destination = posixpath.join(destination, "index.html")
            else:
                destination = location
            links.add((destination, unquote(target.fragment)))
    missing = []
    availability = {}
    for destination, anchor in sorted(links):
        if destination not in availability:
            availability[destination] = (not destination.startswith("../")
                                         and (root / destination).exists())
        if not availability[destination]:
            missing.append(destination)
        elif (anchor and anchor.lower() != "top" and destination in anchors
              and anchor not in anchors[destination]):
            missing.append(f"{destination}#{anchor}")
    if missing:
        raise SystemExit(f"Broken local API navigation ({len(missing)}): {', '.join(missing[:12])}")
    return len(links)


def write_coverage(database, expected, output):
    audit = json.loads((ROOT / "FORMALIZED_RESULTS_AUDIT.json").read_text(encoding="utf-8"))
    selected = {entry["name"] for entry in audit["theorems"]}
    selected |= {
        "LSV.OriginalLSVCoefficientValues.calibrated_weak_existence",
        "LSV.OriginalLSVCoefficientValues.calibrated_weak_existence_point",
        "LSV.OriginalLSVCoefficientValues.original_calibrated_weak_existence",
        "LSV.OriginalLSVCoefficientValues.original_calibrated_weak_existence_point",
    }
    database_uri = database.resolve().as_uri() + "?mode=ro"
    with sqlite3.connect(database_uri, uri=True) as connection:
        indexed = {row[0] for row in connection.execute("SELECT name FROM modules")}
        if expected - indexed:
            raise SystemExit("The doc-gen4 database lacks checked project modules.")
        markdown = {row[0] for row in connection.execute(
            "SELECT DISTINCT module_name FROM module_docs_markdown WHERE trim(text) <> ''"
        )}
        rendered = {}
        for module in sorted(expected):
            for name, documented in connection.execute(
                '''
                SELECT n.name,
                  EXISTS(SELECT 1 FROM declaration_markdown_docstrings AS m
                         WHERE m.module_name=n.module_name AND m.position=n.position
                           AND trim(m.text) <> '')
                  OR EXISTS(SELECT 1 FROM declaration_verso_docstrings AS v
                            WHERE v.module_name=n.module_name AND v.position=n.position)
                FROM name_info AS n WHERE n.module_name=? AND n.render=1
                ''',
                (module,),
            ):
                rendered[name] = bool(documented) or rendered.get(name, False)
    if "DufetelleMath" in expected:
        renames = read_declaration_renames()
        retired = renames.keys() | {row["retired_alias"] for row in renames.values() if "retired_alias" in row}
        if stale := retired & rendered.keys():
            raise SystemExit(f"Retired declarations are still rendered: {', '.join(sorted(stale))}")
    report = {
        "scope": "Project modules and declarations rendered by the checked doc-gen4 build.",
        "checked_modules": len(expected),
        "modules_without_markdown_sections": sorted(expected - markdown),
        "rendered_declarations": len(rendered),
        "rendered_declarations_with_docstrings": sum(rendered.values()),
        "selected_declarations_without_docstrings": sorted(name for name in selected & rendered.keys() if not rendered[name]),
        "selected_declarations_outside_render": sorted(selected - rendered.keys()),
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--smoke", action="store_true", help="Check the power-integrability build.")
    parser.add_argument("--directory", type=Path, default=ROOT / "docbuild/.lake/build/doc")
    parser.add_argument("--navigation", action="store_true", help="Check all local links from project pages.")
    parser.add_argument("--loaded-modules", type=Path, default=ROOT / "verification/local/loaded-modules.txt")
    parser.add_argument("--coverage-output", type=Path, help="Write a coverage inventory from the doc-gen4 database.")
    args = parser.parse_args()
    docs = args.directory

    assets = ("index.html", "references.html", "search.html", "search.js",
              "find/index.html", "declarations/declaration-data.bmp")
    missing = [name for name in assets if not (docs / name).is_file() or (docs / name).stat().st_size == 0]
    if missing:
        raise SystemExit("Missing documentation assets: " + ", ".join(missing))
    references = (docs / "references.html").read_text(encoding="utf-8")
    for doi in ("10.5281/zenodo.23647895", "10.5281/zenodo.23594980"):
        if doi not in references:
            raise SystemExit(f"The bibliography lacks {doi}")

    samples = {
        FOUNDATION: (["LSV.nonnegative_memLp_of_power"], "Mathlib.MeasureTheory.Function.L1Space.Integrable"),
    }
    expected = set(samples)
    if not args.smoke:
        prefixes = {"Examples", "Foundations", "LSV", "FixedPointTheorems", "VerificationImports", "DufetelleMath"}
        expected = {
            name for name in args.loaded_modules.read_text(encoding="utf-8").splitlines()
            if name.split(".", 1)[0] in prefixes
        }
        if not {FOUNDATION, G0, GUIDE, "VerificationImports", *GUIDE_DESTINATIONS} <= expected:
            raise SystemExit("The loaded module inventory is incomplete.")
        base = "LSV.OriginalLSVCoefficientValues"
        curve = base + ".WholeSpaceDensityCurve"
        samples[G0] = (
            [f"{base}.original_calibrated_weak_existence", f"{base}.original_calibrated_weak_existence_point"],
            "LSV.Classical.OriginalGlobalPriceMartingale",
        )
        samples[G0_ENTRY] = (
            [f"{base}.calibrated_weak_existence",
             f"{base}.calibrated_weak_existence_point",
             f"{curve}.OriginalSDEPathLaw.HasPositiveLogPriceDensity",
             f"{curve}.OriginalSDEPathLaw.exists_positive_price_density",
             f"{curve}.CalibratedSDEConclusions.rescale_conditional_variance"],
            G0,
        )

    missing = sorted(name for name in expected if not (docs / module_file(name)).is_file())
    if missing:
        raise SystemExit(f"Missing {len(missing)} project module pages: {', '.join(missing[:10])}")
    for name, (anchors, dependency) in samples.items():
        page = Page(docs / module_file(name))
        if not set(anchors) <= page.anchors:
            raise SystemExit(f"Missing theorem anchors on {name}")
        if not any(name.replace(".", "/") + ".lean" in link for link in page.links):
            raise SystemExit(f"Missing source link on {name}")
        if not any(module_file(dependency).as_posix() in link for link in page.links):
            raise SystemExit(f"Missing dependency link from {name} to {dependency}")
    if not args.smoke:
        index = docs / "index.html"
        for href in Page(index).links:
            url = urlsplit(href)
            if url.scheme or url.netloc:
                continue
            target = docs / unquote(url.path) if url.path else index
            if not target.is_file() or (url.fragment and unquote(url.fragment) not in Page(target).anchors):
                raise SystemExit(f"Broken API index link: {href}")
        registry = ROOT / "science/registry.json"
        if registry.is_file() and "DufetelleMath" in expected:
            for entry in json.loads(registry.read_text(encoding="utf-8"))["results"]:
                module = entry["import_module"]
                if entry["name"] not in Page(docs / module_file(module)).anchors:
                    raise SystemExit(f"Missing registry anchor: {entry['name']} on {module}")
        guide_file = docs / module_file(GUIDE)
        links = set()
        for href in Page(guide_file).links:
            url = urlsplit(href)
            if url.path and not url.scheme and not url.netloc:
                target = docs / url.path.lstrip("/") if url.path.startswith("/") else guide_file.parent / url.path
                links.add(target.resolve())
        for name in sorted(GUIDE_DESTINATIONS):
            target = docs / module_file(name)
            if target.resolve() not in links:
                raise SystemExit(f"Missing guide link from {GUIDE} to {name}")
    if args.coverage_output:
        coverage = write_coverage(docs.parent / "api-docs.db", expected, args.coverage_output)
        if not args.smoke:
            missing = coverage["selected_declarations_outside_render"]
            undocumented = coverage["selected_declarations_without_docstrings"]
            if missing or undocumented:
                raise SystemExit(
                    f"Selected declarations missing from the API reference: {missing}; "
                    f"missing docstrings: {undocumented}"
                )
    if args.navigation:
        print(f"Checked {check_navigation(docs, expected)} distinct local navigation destinations.")
    print(f"Verified {len(expected)} project module pages, sampled theorem anchors and navigation, and the bibliography.")


if __name__ == "__main__":
    main()
