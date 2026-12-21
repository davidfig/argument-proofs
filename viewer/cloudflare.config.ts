import { defineConfig } from "cf/config";

// The public copy at library.codeflyover.app: a snapshot of the viewer and library.json, deployed with `npm run deploy`.
export default defineConfig({
  worker: {
    name: "argument-library",
    compatibilityDate: "2026-11-28",
    domains: ["library.codeflyover.app"],
    workersDev: false,
    previewUrls: false,
    // Every page has its own address, and they're all index.html.
    assets: { notFoundHandling: "single-page-application" },
  },
});
