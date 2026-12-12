// Offline smoke test of the shipped, self-contained HTML file in Chrome.
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { createRequire } from "node:module";
const { chromium } = createRequire(import.meta.url)("playwright-core");
const browser = await chromium.launch({
  headless: true,
  executablePath: process.env.CHROME_BIN,
});
try {
  const page = await browser.newPage({ offline: true, acceptDownloads: true });
  const errors = [];
  page.on("pageerror", (e) => errors.push(e.message));
  page.on("request", (r) => {
    if (/^https?:/.test(r.url())) errors.push(r.url());
  });
  await page.goto(new URL("../viewer/index.html", import.meta.url).href);
  await page.evaluate(() => document.fonts.ready);
  assert(
    await page.evaluate(() =>
      [...document.fonts].some(
        (f) => f.family === "DM Sans" && f.status === "loaded",
      ),
    ),
  );
  for (const width of [1440, 1152, 1061, 1024, 768, 390, 320]) {
    await page.setViewportSize({ width, height: 900 });
    assert.equal(
      await page.evaluate(() => document.documentElement.scrollWidth),
      width,
    );
    assert.equal(await page.locator(".bar").count(), 5);
    const clipped = await page.evaluate(() =>
      [...document.querySelectorAll(".bar,.kpi,.rank button,.filters")]
        .filter((el) => el.scrollWidth > el.clientWidth + 2)
        .map((el) => el.innerText),
    );
    assert.deepEqual(
      clipped,
      [],
      "overflow at " + width + ": " + clipped.join(", "),
    );
  }
  await page.setViewportSize({ width: 390, height: 844 });
  await page.locator("[data-page=limits]").click();
  assert.equal(await page.locator(".bar").count(), 5);
  assert.match(await page.locator(".evidence").innerText(), /16,472/);
  await page.locator("[data-page=compare]").click();
  await page.setViewportSize({ width: 1366, height: 960 });
  await page.locator("#width").selectOption("7");
  await page.locator("#func").selectOption("atan");
  assert.match(await page.locator(".evidence").innerText(), /224/);
  await page.locator("#model").selectOption("fixed");
  assert.match(await page.locator(".evidence").innerText(), /332/);
  assert.match(await page.locator("#slope-test").innerText(), /byte for byte/);
  await page.locator("#width").selectOption("5");
  assert.match(await page.locator("#slope-test").innerText(), /238 versus 234/);
  await page.locator("#model").selectOption("adaptive");
  assert.match(await page.locator("#slope-test").innerText(), /208 versus 206/);
  await page.locator("#width").selectOption("7");
  await page.locator("#model").selectOption("unitary");
  assert.match(await page.locator(".evidence").innerText(), /360/);
  await page.locator("#metric").selectOption("measurements");
  assert(
    await page
      .locator(".ink")
      .evaluateAll((xs) =>
        xs.every((x) => x.getBoundingClientRect().width === 0),
      ),
  );
  await page.locator("[data-format=table]").click();
  await page.locator("button[data-row=template]").click();
  assert.match(await page.locator(".evidence").innerText(), /552/);
  await page.locator("summary").click();
  assert.equal(await page.locator("code").count(), 4);
  await page.reload();
  assert.equal(await page.locator("tr.active").count(), 1);
  await page.locator("[data-page=circuit]").click();
  await page.locator("#func").selectOption("asin");
  assert.match(await page.locator(".evidence").innerText(), /3,698/);
  assert.equal(await page.locator("button.bar[data-row=fixed]").count(), 1);
  await page.locator("button.bar[data-row=fixed]").click();
  assert.match(await page.locator(".evidence").innerText(), /15,617/);
  await page.locator("summary").click();
  const fixed = await page.locator(".hashes code").last().innerText();
  const variants = JSON.parse(
    await readFile(new URL("../results/asin_ablation.json", import.meta.url), "utf8"),
  );
  assert.equal(fixed, variants["affine+parity"].control_sha256);
  assert.equal(fixed, variants.literal.control_sha256);
  assert.notEqual(fixed, variants["affine+parity+correction"].control_sha256);
  await page.locator("button.bar[data-row=baseline]").click();
  await page.locator("summary").click();
  assert.equal(await page.locator(".hashes code").last().innerText(), fixed);
  await page.locator("#period").selectOption("4");
  assert.match(await page.locator(".matrix").innerText(), /43,963/);
  await page.locator("#func").selectOption("atan");
  assert.match(await page.locator(".evidence").innerText(), /16,472/);
  const [download] = await Promise.all([
    page.waitForEvent("download"),
    page.locator("#csv").click(),
  ]);
  const content = await readFile(await download.path(), "utf8");
  assert.equal(content.trim().split(/\r?\n/).length, 7);
  assert.match(content, /"16472"/);
  await page.locator("#focus").selectOption("control");
  assert.equal(await page.locator(".bar").count(), 2);
  await page.locator("button.bar[data-row=unitary]").click();
  assert.match(await page.locator(".evidence").innerText(), /25,000/);
  await page.locator("[data-page=review]").click();
  assert.equal(await page.locator("tbody tr").count(), 60);
  await page.locator("[data-report=controls]").click();
  assert.equal(await page.locator("tbody tr").count(), 30);
  await page.locator("[data-report=stress]").click();
  assert.equal(await page.locator("tbody tr").count(), 10);
  assert.equal(await page.locator(".warning").count(), 8);
  assert.deepEqual(errors, []);
  console.log(
    "Offline viewer verified at seven widths, including keyboard-focusable selection, tables, hashes, measurement model, latency, stress cases and CSV export.",
  );
} finally {
  await browser.close();
}
