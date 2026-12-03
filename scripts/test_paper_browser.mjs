// Run against a served release artifact with Playwright (or playwright-core and CHROME_EXECUTABLE).
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { createRequire } from "node:module";
const require = createRequire(import.meta.url);
const { chromium } = require(process.env.PLAYWRIGHT_MODULE || "playwright");
const base = new URL(process.argv[2]);
if (!base.pathname.endsWith("/")) throw new Error("Pass the artifact's base URL with a trailing slash");
const browser = await chromium.launch({executablePath: process.env.CHROME_EXECUTABLE});
const page = await browser.newPage({viewport:{width:1365,height:950}, reducedMotion:"reduce"});
const errors = [];
page.on("pageerror", error => errors.push(String(error)));

try {
  const get = async path => {
    const response = await page.request.get(new URL(path, base).href);
    assert.equal(response.status(), 200, path);
    return response;
  };
  const release = await (await get("site-release.json")).json();
  const bytes = await (await get(release.paperIndex)).body();
  assert.equal(createHash("sha256").update(bytes).digest("hex"), release.paperIndexSha256);
  const idx = JSON.parse(bytes);
  assert.ok(release.readerHtml.pages > 0);
  assert.match(release.readerHtml.sha256, /^[0-9a-f]{64}$/);
  assert.match(release.revision, /^[0-9a-f]{40}$/);
  assert.equal(idx.revision, release.revision);
  assert.equal(idx.graphSha256, release.graphSha256);
  const catalog = Object.entries(idx.papers);
  const [paperId, paper] = catalog.find(([,p]) => Object.keys(p.concepts).some(c => Object.keys(idx.concepts[c] || {}).length));
  const concept = Object.keys(paper.concepts).find(c => Object.keys(idx.concepts[c] || {}).length);
  const visible = page.locator(".bib-card:visible");

  for (const [locale, width] of [["",1365], ["en/",390]]) {
    await page.setViewportSize({width, height:900});
    await page.goto(new URL(locale + "papers.html", base).href);
    await page.waitForSelector("#paper-map:visible");
    assert.equal(await page.locator("#paper-collection").inputValue(), "catalog");
    assert.match(await page.locator("#explorer-status").innerText(), new RegExp(String(catalog.length)));
    const knownYears = catalog.map(([,p]) => Number(p.year)).filter(y => y > 0);
    assert.equal(Number(await visible.first().getAttribute("data-year")), Math.max(...knownYears));
    await page.selectOption("#paper-sort","oldest");
    assert.equal(Number(await visible.first().getAttribute("data-year")), Math.min(...knownYears));
    await page.click("#paper-next");
    assert.match(await page.locator("#paper-page").innerText(), /2/);
    await page.selectOption("#paper-from", String(paper.year));
    await page.selectOption("#paper-to", String(paper.year));
    await page.selectOption("#paper-concept", concept);
    await page.fill("#explorer-search", paperId);
    assert.equal(await visible.count(), 1);
    assert.equal(await visible.first().getAttribute("id"), paperId);
    await visible.getByRole("button").last().click();
    const evidence = page.locator("#paper-evidence");
    const witness = paper.concepts[concept];
    for (const [fqn, module] of [witness.from, witness.to]) {
      const link = evidence.getByRole("link", {name:fqn, exact:true});
      const url = new URL(await link.getAttribute("href"), page.url());
      assert.equal(decodeURIComponent(url.hash.slice(1)), fqn);
      assert.ok(url.pathname.endsWith(module + ".html"));
      const html = await (await get(url.href)).text();
      assert.ok(html.includes('id="' + fqn + '"'), fqn);
    }
    assert.ok((await evidence.locator("a").evaluateAll(links => links.map(a => a.href)))
      .some(url => url.includes("/blob/" + idx.revision + "/")));
    await page.locator(".paper-map-column").last().locator("button").first().focus();
    await page.keyboard.press("Enter");
    assert.match(await evidence.innerText(), new RegExp(concept));
    await page.fill("#explorer-search", "no-such-qatlib-paper-000000");
    assert.equal(await visible.count(), 0);
    await page.click("#paper-reset");
    await page.selectOption("#paper-collection","references");
    await page.selectOption("#chapter-filter", {index:1});
    assert.ok(await visible.count() > 0);
    await page.click("#paper-reset");
    await page.selectOption("#paper-from", String(Math.max(...knownYears)));
    await page.selectOption("#paper-to", String(Math.min(...knownYears)));
    assert.equal(await visible.count(), 0);
    await page.click("#paper-reset");
    assert.equal(await page.evaluate(() => document.documentElement.scrollWidth > window.innerWidth), false);
    const guide = new URL(await page.locator(".paper-links a").first().getAttribute("href"), page.url());
    assert.equal(guide.pathname, new URL(locale + "contributing.html", base).pathname);
    if (release.intakeSkill) {
      const archive = page.locator(".paper-links a[download]");
      assert.equal(new URL(await archive.getAttribute("href"), page.url()).href, new URL(release.intakeArchive, base).href);
      assert.equal((await (await get(release.intakeArchive)).body()).readUInt16LE(0), 0x4b50);
      assert.equal(guide.hash, "#paper-intake");
      await page.goto(guide.href);
      assert.equal(await page.locator("#paper-intake").count(), 1);
      const skillLink = page.locator('a[href*="assets/skills/"][href$="SKILL.md"]').first();
      assert.equal(new URL(await skillLink.getAttribute("href"), page.url()).href, new URL(release.intakeSkill, base).href);
      assert.match(await (await get(release.intakeSkill)).text(), /qatlib-public-paper-intake/);
    }
  }
  const noEdges = catalog.find(([,p]) => !Object.keys(p.concepts).length);
  if (noEdges) {
    await page.goto(new URL("en/papers.html#" + encodeURIComponent(noEdges[0]), base).href);
    await page.waitForSelector("#paper-map:visible");
    await page.fill("#explorer-search", noEdges[0]);
    assert.ok(await visible.count() >= 1);
    assert.equal(await page.locator("#paper-evidence a").count(), 0);
  }
  await page.route("**/paper-index.json*", route => route.fulfill({
    contentType: "application/json", body: JSON.stringify({...idx, revision: "stale"})
  }));
  await page.goto(new URL("en/papers.html", base).href);
  await page.waitForSelector("#paper-index-error:visible");
  assert.equal(await page.locator("#paper-map").isHidden(), true);
  await page.fill("#explorer-search", paperId);
  assert.equal(await visible.first().getAttribute("id"), paperId);
  const plain = await browser.newPage({javaScriptEnabled:false});
  await plain.goto(new URL("en/papers.html", base).href);
  assert.equal(await plain.locator(".bib-card[data-catalog='1']:visible").count(), catalog.length);
  await plain.close();
  assert.deepEqual(errors, []);
  console.log(JSON.stringify({revision: idx.revision, papers: catalog.length, paperId, concept,
                             noScript: true, desktop: true, mobile: true, skill: !!release.intakeSkill}));
} finally {
  await browser.close();
}
