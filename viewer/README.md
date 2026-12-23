# The viewer

Shows `library.json` as pages a person can read, with every step opening into what it rests on. It only reads.

```bash
node viewer/server.mjs
```

Then open http://localhost:5420/. The page updates itself when `library.json` changes. `--port` and `--library <file>` change where it listens and what it reads. There's nothing to install: Node is the only thing it needs.

- `server.mjs`: serves the files and says when the library changes.
- `web/data.js`: turns the file into something with lookups. Nothing else reads the format in `docs/library-format.md`.
- `web/views.js`: one function per page, from the library to HTML. No DOM.
  - **Group by** (`/groups`) sorts every argument by one thing about it: the ideas it relies on, area, what happened, what it ends on, how far down, how far dug. Keys 1–6 regroup. Select a group to follow its arguments, and they stay lit wherever they land.
  - **Walking from an idea** (`/walk/<word>`) shows the ideas it's used with most, the ones it's defined with, and the arguments that use it, most surprising first. The way you came is kept in the address.
- `sketches/`: experiments with made-up data. Nothing else uses them, and they aren't deployed.
- `web/app.js`: addresses, opening and closing, the keyboard, the map's lines, reloading.
- `test/`: `cd viewer && npm test` renders every page of the real library and of 300 made-up arguments, and follows every link. `node viewer/test/generate.mjs big.json 300` writes the made-up ones to a file for `--library`.

## The online copy

https://library.codeflyover.app/ is a public snapshot. It doesn't follow `library.json`: deploy again to update it.

```bash
npm install
npm run deploy
```

This runs the tests, builds `dist/` from the current `library.json`, and sends it to Cloudflare with the `cf` CLI, which needs `cf auth login` once. Everything in `library.json` becomes public. `build.mjs` and `cloudflare.config.ts` are only for this, and so is the one package.
