"""Add the release identity and mathematical entry points to doc-gen4's HTML."""
from html import escape
import json
from pathlib import Path
import re
import tomllib

from library_inventory import ROOT


def install(directory: Path, module_count: int) -> None:
    version = tomllib.loads((ROOT / "lakefile.toml").read_text())["version"]
    registry = json.loads((ROOT / "science/registry.json").read_text())["results"]
    citations = json.loads((ROOT / "science/citations.json").read_text())
    works = citations["works"]
    release = next(item for item in works.values()
                   if item["type"] == "Software" and item.get("version") == version)
    results = {r["id"]: r for r in registry}
    title = f"DufetelleMath {version}"

    def result(key, title):
        r = results["dfm.calibration." + key]
        path = r["import_module"].replace(".", "/") + ".html"
        locator = citations["results"].get(r["name"], {}).get("locator")
        prefix = f"{escape(locator)} · " if locator else ""
        return f'<li><a href="{path}#{escape(r["name"])}">{prefix}{escape(title)}</a></li>'

    def paper(key):
        doi = works[key]["doi"]
        return f'<a href="https://doi.org/{doi}">{doi}</a>'

    markup = f"""
    <section class="dfm">
      <p class="edition">Lean 4 API reference · Romain Dufetelle</p>
      <h1>{title}</h1>
      <p>Search by declaration name or browse {module_count:,} library modules.
      Each entry links to the Lean source. The <a href="https://dufetelle.com/mathematics/catalogue/">scientific catalogue</a>
      gives the hypotheses and proof outlines for {len(results)} selected results.</p>
      <div class="links"><a href="DufetelleMath.html">Library imports</a>
        <a href="LSV/Guide.html">Mathematical guide</a>
        <a href="Examples/ReusableResults.html">Lean examples</a>
        <a href="references.html">References</a></div>
      <h2>Exact calibration</h2>
      <p>Choose an English preprint below or use the
      <a href="https://dufetelle.com/dufetellemath/papers/">complete proof index</a> to find a numbered statement.</p>
      <article><h3><a href="LSV/Calibration/CIR.html">CIR variance factors</a></h3>
        <ul>{result('cir-first-weak', 'Weak existence for every positive Feller index')}
        {result('cir-sharp-holder', 'Strong existence under spatial regularity')}
        {result('cir-prescribed-mean', 'Uniqueness for a prescribed conditional mean')}</ul>
        <p>Preprint · {paper("cir")}</p></article>
      <article><h3><a href="LSV/Calibration/V5.html">General stochastic factors</a></h3>
        <ul>{result('weak-v5', 'Weak existence and exact calibration')}
        {result('strong-v5', 'Strong realization with an autonomous factor')}
        {result('calls-target', 'Equality of European call prices')}</ul>
        <p>Preprint · {paper("lsv")}</p></article>
      <h2>Mathematical foundations</h2>
      <div class="links"><a href="Foundations/Analysis.html">Analysis</a>
        <a href="Foundations/MeasureTheory.html">Measure theory</a>
        <a href="Foundations/Probability.html">Probability</a>
        <a href="LSV/Scalar/TargetDiffusion.html">Scalar diffusions</a></div>
      <h2>Software and reproducibility</h2>
      <p>Version {version} · <a href="https://doi.org/{release['doi']}">{release['doi']}</a></p>
      <div class="links"><a href="https://github.com/dufeteller/dufetelle-math/releases/tag/v{version}">Release</a>
        <a href="https://dufetelle.com/use/">Install</a>
        <a href="https://dufetelle.com/verification/">Verify the proofs</a>
        <a href="https://dufetelle.com/citation/">Cite DufetelleMath</a></div>
    </section>"""
    style = """<style>
    main{margin-bottom:4rem}
    .dfm{font-family:system-ui,sans-serif;line-height:1.6;overflow-wrap:anywhere;padding:1.2rem .55rem}
    .dfm .edition{font-size:.8rem;letter-spacing:.07em;text-transform:uppercase}
    .dfm h1,.dfm h2,.dfm h3{font-family:Georgia,serif;line-height:1.15;font-weight:normal;margin:0 0 .7rem}
    .dfm h1{font-size:clamp(2rem,4vw,3.55rem);letter-spacing:-.04em}
    .dfm h2{border-top:1px solid var(--hamburger-border-color);padding-top:1.4rem;margin-top:1.6rem}
    .dfm article{margin:1rem 0;padding:1rem 1.2rem;background:var(--header-bg);border-left:3px solid var(--link-color)}
    .dfm article p{margin:0;font-size:.88rem}
    .dfm li{margin:.4rem 0}.dfm ul{padding-left:1.15rem}
    .dfm .links{display:flex;flex-wrap:wrap;gap:.45rem 1.2rem}
    .dfm a{text-underline-offset:.18em}
    </style>"""
    index = directory / "index.html"
    html = index.read_text()
    html = re.sub(r"<title>.*?</title>", f"<title>{title} · Lean API reference</title>", html)
    html = html.replace("</head>", style + "</head>")
    html = html.replace('<iframe src="./navbar.html"', '<iframe title="Module navigation" src="./navbar.html"')
    html = re.sub(r'<main>.*?</main>', '<main><a id="top"></a>' + markup + '</main>', html, flags=re.S)
    if 'class="dfm"' not in html:
        raise ValueError("Unexpected doc-gen4 index layout")
    index.write_text(html)
    for page in directory.rglob("*.html"):
        html = page.read_text()
        relative = "../" * (len(page.relative_to(directory).parts) - 1)
        updated = html.replace("<span>Documentation</span>",
                               f'<span><a href="{relative}index.html">{title}</a></span>', 1)
        updated = updated.replace('name="q" autocomplete="off"', 'name="q" aria-label="Search Lean declarations" autocomplete="off"')
        if html != updated:
            page.write_text(updated)
