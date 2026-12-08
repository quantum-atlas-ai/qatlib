#!/usr/bin/env python3
"""Optional real-browser layout checks for a served, pinned Metadata portal.

Requires Playwright. Example:
  python scripts/test_live_reader_browser.py https://quantum-atlas-ai.github.io/qatlib/
Pass --assets scripts/site to rehearse local frontend changes against live data.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
from urllib.parse import urljoin

from playwright.sync_api import sync_playwright


def run(base: str, assets: Path | None, paper: str, unit: str) -> list[dict]:
    results = []
    with sync_playwright() as p:
        browser = p.chromium.launch(executable_path=os.environ.get("CHROME_EXECUTABLE"))
        for width, height in [(1440, 1000), (1024, 768), (390, 844)]:
            for route, keys in [
                (f"papers/{paper}/", ["overview", "coverage", "claims", "supplemental", "errata", "theorems", "relations"]),
                (f"en/papers/{paper}/", ["overview", "coverage", "claims", "supplemental", "errata", "theorems", "relations"]),
                (f"units/{unit}/", ["overview", "related-papers", "modules", "theorems", "relations"]),
            ]:
                page = browser.new_page(viewport={"width": width, "height": height}, reduced_motion="reduce")
                errors = []
                page.on("pageerror", lambda error: errors.append(str(error)))
                if assets:
                    def handler(name: str, media: str):
                        return lambda route: route.fulfill(path=assets / name, content_type=media)
                    for name, media in [("metadata-live-reader.js", "application/javascript"), ("metadata-reader.css", "text/css")]:
                        page.route("**/assets/" + name, handler(name, media))
                page.goto(urljoin(base, route), wait_until="domcontentloaded")
                page.locator("[data-reader-ready=true]").wait_for(timeout=45000)
                assert page.locator("[data-section-target]").count() == len(keys), route
                assert page.locator("[data-reader-section]").count() == len(keys), route
                for target in keys:
                    tab = page.locator(f'[data-section-target="{target}"]')
                    tab.click()
                    page.wait_for_url("**#" + target)
                    # Short final sections may be visible at the bottom without reaching
                    # the top; check both the visible heading and active navigation.
                    page.wait_for_function(
                        """target => {
                          const h=document.getElementById(target);
                          const tab=document.querySelector('[data-section-target='+target+']');
                          const header=document.querySelector('.site-header');
                          const side=document.querySelector('.mr-section-sidebar');
                          const bottom=matchMedia('(max-width:850px)').matches
                            ? Math.max(header.getBoundingClientRect().bottom,side.getBoundingClientRect().bottom)
                            : header.getBoundingClientRect().bottom;
                          const rect=h.getBoundingClientRect();
                          return rect.top>=bottom-3&&rect.top<innerHeight&&tab.getAttribute('aria-current')==='location';
                        }""",
                        arg=target, timeout=12000,
                    )
                if route.startswith(("papers/", "en/papers/")):
                    assert page.locator(".mr-grades [data-dimension]").count() == 4
                    for summary in page.locator(".mr-grade-evidence summary").all():
                        summary.click()
                    widths = page.locator(".mr-grades").evaluate(
                        "el => [el,...el.children].map(x=>[x.clientWidth,x.scrollWidth])")
                    assert all(scroll <= client + 1 for client, scroll in widths), (route, width, widths)
                doc = page.evaluate("({client:document.documentElement.clientWidth,scroll:document.documentElement.scrollWidth})")
                assert doc["scroll"] <= doc["client"] + 1, (route, width, doc)
                assert not errors, errors
                results.append({"route": route, "width": width, "sections": len(keys), "overflow": False})
                page.close()
        browser.close()
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", help="Served portal base URL with trailing slash")
    parser.add_argument("--assets", type=Path, help="Optional local replacement frontend assets")
    parser.add_argument("--paper", default="QuantumSearch05")
    parser.add_argument("--unit", default="Concepts/HhlErrorBridge")
    args = parser.parse_args()
    print(json.dumps(run(args.base.rstrip("/") + "/", args.assets, args.paper, args.unit), indent=2))


if __name__ == "__main__":
    main()
