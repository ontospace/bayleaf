import { defineConfig } from "@playwright/test"

export default defineConfig({
  testDir: "./e2e",
  timeout: 90_000,
  expect: {
    timeout: 30_000,
  },
  fullyParallel: false,
  retries: 0,
  reporter: "list",
  use: {
    baseURL: "http://127.0.0.1:4173/bayleaf/",
    headless: true,
    viewport: { width: 1440, height: 900 },
  },
  webServer: {
    command: "npx vite preview --port 4173 --strictPort --host 127.0.0.1",
    env: {
      VITE_BASE_PATH: "/bayleaf/",
    },
    url: "http://127.0.0.1:4173/bayleaf/",
    reuseExistingServer: !process.env.CI,
    timeout: 30_000,
  },
})
