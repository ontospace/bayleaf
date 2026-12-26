import { expect, test } from "@playwright/test"

test.describe("bayleaf playground", () => {
  test("loads cleanly with cross-origin isolation and zero console errors", async ({ page }) => {
    const errors: string[] = []
    page.on("pageerror", (err) => errors.push(err.message))
    page.on("console", (msg) => {
      if (msg.type() === "error") errors.push(msg.text())
    })

    await page.goto("")
    await expect(page.getByText("bayleaf", { exact: true })).toBeVisible()
    await expect(page.getByText("Dafny 4.11.0 in WebAssembly")).toBeVisible()

    const isolated = await page.evaluate(() => window.crossOriginIsolated)
    expect(isolated).toBe(true)

    // Wait for live analysis to populate symbols (Outline count > 0)
    await expect(page.getByRole("button", { name: /Outline \([1-9]/ })).toBeVisible()

    // Status bar displays live cursor position and analysis status
    await expect(page.getByText("Ln 1, Col 1")).toBeVisible()
    await expect(page.getByRole("button", { name: "Resolved" })).toBeVisible()

    // Clickable controls expose pointer cursor
    for (const btn of [
      page.getByRole("button", { name: "Verify", exact: true }).first(),
      page.getByRole("button", { name: "Examples" }),
      page.getByRole("button", { name: "Translate" }),
      page.getByRole("button", { name: "Problems" }),
      page.getByRole("button", { name: "Keyboard shortcuts" }),
    ]) {
      const cursor = await btn.evaluate((el) => getComputedStyle(el).cursor)
      expect(cursor).toBe("pointer")
    }

    // Keyboard shortcuts modal opens and closes with Escape
    await page.getByRole("button", { name: "Keyboard shortcuts" }).click()
    await expect(page.getByRole("dialog", { name: "Keyboard shortcuts" })).toBeVisible()
    await page.keyboard.press("Escape")
    await expect(page.getByRole("dialog", { name: "Keyboard shortcuts" })).toHaveCount(0)

    expect(errors).toEqual([])
  })

  test("verifies fast-path arithmetic in pure Rust", async ({ page }) => {
    await page.goto("")
    await page.getByRole("button", { name: "Examples" }).click()
    await page.getByRole("button", { name: /Fast-Path Arithmetic/ }).first().click()
    await page.getByRole("button", { name: "Verify", exact: true }).first().click()

    await expect(page.getByText(/Rust Fast-Path/).first()).toBeVisible()
    await expect(page.getByText(/verified/i).first()).toBeVisible()
  })

  test("shows a trap of the WASM module as an error and verifies again after it", async ({ page }) => {
    await page.addInitScript(() => {
      const keep = (result: unknown) => {
        const exports = (result as WebAssembly.WebAssemblyInstantiatedSource).instance.exports
        const state = window as unknown as { coreMemory?: unknown }
        if ("compile_project_to_vcs_session" in exports) state.coreMemory ??= exports.memory
        return result
      }
      const { instantiateStreaming } = WebAssembly
      WebAssembly.instantiateStreaming = (async (...args: Parameters<typeof instantiateStreaming>) =>
        keep(await instantiateStreaming(...args))) as typeof instantiateStreaming
    })
    await page.goto("")
    await page.getByRole("button", { name: "Examples" }).click()
    await page.getByRole("button", { name: /Fast-Path Arithmetic/ }).first().click()
    const verify = page.getByRole("button", { name: "Verify", exact: true }).first()
    await verify.click()
    await expect(page.getByText(/3 verified/).first()).toBeVisible()

    await page.evaluate(() => {
      const { coreMemory } = window as unknown as { coreMemory: WebAssembly.Memory }
      new Uint8Array(coreMemory.buffer).fill(0xff)
    })
    await verify.click()
    await expect(page.getByText(/Internal error in bayleaf/).first()).toBeVisible()
    await verify.click()
    await expect(page.getByText(/Rust Fast-Path/).first()).toBeVisible()
    await expect(page.getByText(/Internal error in bayleaf/)).toHaveCount(0)
  })

  test("verifies binary search with Z3 WASM and shows counterexample on broken proof", async ({
    page,
  }) => {
    await page.goto("")
    await page.getByRole("button", { name: "Verify", exact: true }).first().click()
    await expect(page.getByText(/verified/).first()).toBeVisible({ timeout: 60_000 })
    await expect(page.getByText("BinarySearch").first()).toBeVisible()

    // Inspect SMT action opens SMT-LIB2 tab for the selected VC
    await page.getByRole("button", { name: "Inspect SMT" }).first().click()
    await expect(page.locator("select").first()).toHaveValue(/^vc:\d+$/)
    await page.getByRole("button", { name: /^Verify\s+\d+$/ }).click()

    await page.getByRole("button", { name: "Examples" }).click()
    await page.getByRole("button", { name: /Counterexample Demo/ }).click()
    await page.getByRole("button", { name: "Verify", exact: true }).first().click()

    await expect(page.getByText(/1 failed/)).toBeVisible({ timeout: 60_000 })
    await expect(page.getByText("Counterexample")).toBeVisible()
  })

  test("formats code, shows live errors, translates 6 targets, and runs JS + tests", async ({
    page,
  }) => {
    await page.goto("")
    await page.getByRole("button", { name: "Examples" }).click()
    await page.getByRole("button", { name: /Runnable \+ \{:test\}/ }).first().click()

    // Run Main()
    await page.getByRole("button", { name: "Run Main()" }).click()
    await expect(page.getByText("fib(10) = 55")).toBeVisible({ timeout: 30_000 })

    // Run {:test}
    await page.getByRole("button", { name: /Run \{:test\}/ }).click()
    await expect(page.getByText("TestFibBase: PASSED")).toBeVisible()
    await expect(page.getByText("TestFibTen: PASSED")).toBeVisible()

    // Translate to all 6 targets
    await page.getByRole("button", { name: "Translate" }).click()
    for (const label of ["Rust", "JavaScript", "Python", "Go", "C#", "Java"]) {
      await page.getByRole("button", { name: label, exact: true }).click()
      await expect(page.locator(".cm-editor").nth(1)).not.toContainText("Translation failed")
    }

    // Boogie IR & SMT-LIB2 inspection
    await page.getByRole("button", { name: "Boogie IR" }).click()
    await expect(page.locator(".cm-editor").nth(1)).toContainText("bayleaf lowered declarations")

    // Multi-file example
    await page.getByRole("button", { name: "Examples" }).click()
    await page.getByRole("button", { name: /Multi-File Project/ }).click()
    await expect(page.getByRole("button", { name: "math.dfy", exact: true })).toBeVisible()
    await page.getByRole("button", { name: "Verify", exact: true }).first().click()
    await expect(page.getByText(/verified/).first()).toBeVisible({ timeout: 60_000 })

    // Standard Library (Std.*) example
    await page.getByRole("button", { name: "Examples" }).click()
    await page.getByRole("button", { name: /Standard Library/ }).click()
    await page.getByRole("button", { name: "Verify", exact: true }).first().click()
    await expect(page.getByText(/verified/).first()).toBeVisible({ timeout: 60_000 })

    // Share permalink round-trip
    await page.getByRole("button", { name: "Share" }).click()
    await expect(page.getByText("Copied")).toBeVisible()
    const hash = await page.evaluate(() => window.location.hash)
    expect(hash.startsWith("#v1=")).toBe(true)

    await page.goto(hash)
    await expect(page.locator(".cm-content").first()).toContainText("Std.Wrappers")
  })

  test("reports live syntax error and clears on format/fix", async ({ page }) => {
    await page.goto("")
    const editor = page.locator(".cm-content").first()
    await editor.click()
    await page.keyboard.press("ControlOrMeta+A")
    await page.keyboard.type("method Broken( {")

    await page.getByRole("button", { name: /Problems/ }).click()
    await expect(page.getByRole("button", { name: /Problems\s+[1-9]/ })).toBeVisible()

    // Now test formatter on valid unformatted snippet
    await editor.click()
    await page.keyboard.press("ControlOrMeta+A")
    await page.keyboard.press("Backspace")
    await page.keyboard.insertText("method M(x:int) returns (y:int)\n{\ny:=x+1;\n}")
    await page.getByRole("button", { name: "Format" }).click()
    await expect(editor).toContainText("y:=x+1;")
    await expect(page.getByRole("status")).toContainText(/Formatted|already formatted/)
    await expect(page.getByRole("button", { name: /Problems\s+[1-9]/ })).toHaveCount(0)
  })

  test("exposes complete SEO metadata, structured data, static files, and About FAQ modal", async ({
    page,
    request,
  }) => {
    await page.goto("")
    const title = await page.title()
    expect(title).toContain("Dafny Playground")

    const canonical = await page.locator('link[rel="canonical"]').getAttribute("href")
    expect(canonical).toBe("https://ontospace.github.io/bayleaf/")

    const ogTitle = await page.locator('meta[property="og:title"]').getAttribute("content")
    expect(ogTitle).toContain("Dafny Playground")

    const ogImage = await page.locator('meta[property="og:image"]').getAttribute("content")
    expect(ogImage).toBe("https://ontospace.github.io/bayleaf/og-image.png")

    const twitterCard = await page.locator('meta[name="twitter:card"]').getAttribute("content")
    expect(twitterCard).toBe("summary_large_image")

    const jsonLdRaw = await page.locator('script[type="application/ld+json"]').textContent()
    const jsonLd = JSON.parse(jsonLdRaw || "{}") as { "@graph": { "@type": string }[] }
    const types = jsonLd["@graph"].map((node) => node["@type"])
    expect(types).toContain("WebApplication")
    expect(types).toContain("FAQPage")

    for (const asset of [
      "robots.txt",
      "sitemap.xml",
      "site.webmanifest",
      "favicon.svg",
      "og-image.png",
    ]) {
      const resp = await request.get(asset)
      expect(resp.status(), `${asset} HTTP status`).toBe(200)
    }

    await page.getByRole("button", { name: "About & FAQ" }).click()
    await expect(page.getByRole("dialog", { name: "About and FAQ" })).toBeVisible()
    await page.keyboard.press("Escape")
    await expect(page.getByRole("dialog", { name: "About and FAQ" })).toHaveCount(0)
  })
})
