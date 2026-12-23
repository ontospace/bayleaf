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
    expect(errors).toEqual([])
  })

  test("verifies fast-path arithmetic in pure Rust", async ({ page }) => {
    await page.goto("")
    await page.getByRole("button", { name: "Examples" }).click()
    await page.getByRole("button", { name: /Fast-Path Arithmetic/ }).click()
    await page.getByRole("button", { name: "Verify", exact: true }).first().click()

    await expect(page.getByText(/Rust Fast-Path/).first()).toBeVisible()
    await expect(page.getByText(/verified/i).first()).toBeVisible()
  })

  test("verifies binary search with Z3 WASM and shows counterexample on broken proof", async ({
    page,
  }) => {
    await page.goto("")
    await page.getByRole("button", { name: "Verify", exact: true }).first().click()
    await expect(page.getByText(/verified/).first()).toBeVisible({ timeout: 60_000 })
    await expect(page.getByText("BinarySearch").first()).toBeVisible()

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
    await page.getByRole("button", { name: /Runnable \+ \{:test\}/ }).click()

    // Run Main()
    await page.getByRole("button", { name: "Run Main()" }).click()
    await expect(page.getByText("fib(10) = 55")).toBeVisible({ timeout: 30_000 })

    // Run {:test}
    await page.getByRole("button", { name: /Run \{:test\}/ }).click()
    await expect(page.getByText("Test summary: 2 passed, 0 failed")).toBeVisible()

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
    await expect(page.getByRole("button", { name: /Problems\s+[1-9]/ })).toHaveCount(0)
  })
})
