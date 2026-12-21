// Writes dist/: the viewer as plain files, with library.json as it is right now.
import { cpSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { buildLibrary } from './web/data.js'

const at = (path) => fileURLToPath(new URL(path, import.meta.url))
const text = readFileSync(at('../library.json'), 'utf8')
const library = buildLibrary(JSON.parse(text))
if (!library.arguments.length) throw new Error('library.json has no arguments in it, so nothing was built.')

rmSync(at('dist'), { recursive: true, force: true })
mkdirSync(at('dist'))
// Named one by one, so a stray file in web/ never goes public.
for (const name of ['app.js', 'data.js', 'html.js', 'views.js', 'style.css', 'icon.svg']) cpSync(at(`web/${name}`), at(`dist/static/${name}`))
writeFileSync(at('dist/library.json'), text)
// A snapshot has no server to say when the library changes, and it stays out of search results.
const page = readFileSync(at('web/index.html'), 'utf8')
  .replace('<html lang="en">', '<html lang="en" data-snapshot>')
  .replace('<title>', '<meta name="robots" content="noindex">\n<title>')
if (!page.includes('data-snapshot') || !page.includes('noindex')) throw new Error('index.html changed shape. Fix build.mjs.')
writeFileSync(at('dist/index.html'), page)
console.log(`Built dist/ with ${library.arguments.length} arguments, from the library written ${library.generated}`)
