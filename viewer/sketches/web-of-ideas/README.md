# Sketch: a web of 5,000 arguments

A throwaway sketch for seeing the library from far up. It is not part of the viewer. The deploy doesn't include it, and the viewer's own code doesn't use it.

**Most of its data is made up.** It adds about 5,000 invented arguments to the 43 real ones, so the page can be tried at the size the library is meant to grow to. The invented ones come from 24 hidden topics, so the categories it finds are partly built in. Judge the interface, not what it finds.

## What it tries

- **Categories found from links:** arguments are grouped by the ideas they share (Louvain, resolution 3.4; try another with `?g=2.6`).
- **Fast pivots:** keys 1–5 regroup by shared ideas, area, what happened, what it ends on, or how far down. A selected group stays lit wherever it lands, and the side panel shows where it went.
- **Gravity:** dots pop out and settle into the same layout on every visit.
- **Going in:** a category's ideas as a small graph, then walking from one idea to its neighbours.

## Building it

```bash
node viewer/sketches/web-of-ideas/build.mjs
```

Run it from the repo root after `library.json` has been written. It writes `index.html` next to it (ignored by git), which opens straight from disk.
