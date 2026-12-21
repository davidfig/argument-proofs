# The viewer

Shows `library.json` as pages a person can read, with every step opening into what it rests on. It only reads.

```bash
node viewer/server.mjs
```

Then open http://localhost:5420/. The page updates itself when `library.json` changes. `--port` and `--library <file>` change where it listens and what it reads. There's nothing to install: Node is the only thing it needs.

- `server.mjs`: serves the files and says when the library changes.
- `web/data.js`: turns the file into something with lookups. Nothing else reads the format in `docs/library-format.md`.
- `web/views.js`: one function per page, from the library to HTML. No DOM.
- `web/app.js`: addresses, opening and closing, the keyboard, the map's lines, reloading.
- `test/`: `cd viewer && npm test` renders every page of the real library and of 300 made-up arguments, and follows every link. `node viewer/test/generate.mjs big.json 300` writes the made-up ones to a file for `--library`.
