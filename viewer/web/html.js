// A small template tag: everything put into it is escaped unless it came from the tag itself.
class Raw {
  constructor(text) { this.text = text }
  toString() { return this.text }
}
const escapes = { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }
export const escape = (text) => String(text).replace(/[&<>"']/g, (c) => escapes[c])

const put = (value) => {
  if (value === null || value === undefined || value === false || value === true) return ''
  if (value instanceof Raw) return value.text
  if (Array.isArray(value)) return value.map(put).join('')
  return escape(value)
}
export const html = (strings, ...values) =>
  new Raw(strings.reduce((out, part, i) => out + put(values[i - 1]) + part))
export const raw = (text) => new Raw(text)
