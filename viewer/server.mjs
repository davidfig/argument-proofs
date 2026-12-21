// The dev server: serves web/, library.json, and an event each time that file changes.
//   node viewer/server.mjs [--port 5420] [--library path/to/library.json]
import { createServer } from 'node:http'
import { readFile } from 'node:fs/promises'
import { watchFile } from 'node:fs'
import { dirname, extname, join, normalize, resolve, sep } from 'node:path'
import { fileURLToPath } from 'node:url'

const here = dirname(fileURLToPath(import.meta.url))
const web = join(here, 'web')
const option = (name, fallback) => {
  const at = process.argv.indexOf(`--${name}`)
  return at > 0 ? process.argv[at + 1] : fallback
}
const port = Number(option('port', process.env.PORT ?? 5420))
const library = resolve(option('library', join(here, '..', 'library.json')))
const types = {
  '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.svg': 'image/svg+xml', '.json': 'application/json',
}

const listeners = new Set()
// Polling rather than fs.watch, because the watcher replaces the file instead of writing into it.
watchFile(library, { interval: 700 }, (now, before) => {
  if (now.mtimeMs !== before.mtimeMs) for (const res of listeners) res.write('data: changed\n\n')
})

const server = createServer(async (req, res) => {
  const send = (status, type, body) => {
    res.writeHead(status, { 'Content-Type': `${type}; charset=utf-8`, 'Cache-Control': 'no-store' })
    res.end(req.method === 'HEAD' ? undefined : body)
  }
  if (req.method !== 'GET' && req.method !== 'HEAD') return send(405, 'text/plain', 'This server only reads.')
  let path
  try {
    path = decodeURIComponent(new URL(req.url, 'http://localhost').pathname)
  } catch {
    return send(400, 'text/plain', 'Bad address')
  }
  if (path === '/events') {
    res.writeHead(200, { 'Content-Type': 'text/event-stream', 'Cache-Control': 'no-store' })
    res.write(': hello\n\n')
    listeners.add(res)
    req.on('close', () => listeners.delete(res))
    return
  }
  try {
    if (path === '/library.json') return send(200, types['.json'], await readFile(library))
    if (path.startsWith('/static/')) {
      const file = normalize(join(web, path.slice('/static/'.length)))
      if (!file.startsWith(web + sep)) return send(404, 'text/plain', 'Not found')
      return send(200, types[extname(file)] ?? 'application/octet-stream', await readFile(file))
    }
    // Every other address is a page, and ids have dots in them, so don't look at the extension.
    return send(200, types['.html'], await readFile(join(web, 'index.html')))
  } catch (error) {
    if (error.code === 'ENOENT' || error.code === 'EISDIR') return send(404, 'text/plain', 'Not found')
    console.error(error)
    return send(500, 'text/plain', 'Something went wrong')
  }
})
server.on('error', (error) => {
  console.error(error.code === 'EADDRINUSE' ? `Port ${port} is already in use.` : error)
  process.exit(1)
})
server.listen(port, '127.0.0.1', () => console.log(`Argument viewer: http://localhost:${port}/  (reading ${library})`))
