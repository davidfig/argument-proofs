// Builds index.html: page.html with the real library's arguments and words put in.
import {readFileSync,writeFileSync} from 'node:fs'
import {fileURLToPath} from 'node:url'
import {buildLibrary} from '../../web/data.js'
const dir=fileURLToPath(new URL('.',import.meta.url))
const lib=buildLibrary(JSON.parse(readFileSync(fileURLToPath(new URL('../../../library.json',import.meta.url)),'utf8')))
const reach=ids=>{const seen=new Set(),q=[...ids];while(q.length){const i=q.pop();if(seen.has(i))continue;seen.add(i);const x=lib.get(i);if(x?.kind==='result')q.push(...x.uses)}return seen}
const short=id=>id.split('.').pop()
const words={}
for(const w of lib.words)words[w]=lib.phrasesFor(w).map(p=>({id:p.id,says:p.says,uses:lib.phrases.filter(q=>q!==p&&new RegExp('\\b'+short(q.id)+'\\b').test(p.lean??'')).map(q=>q.id)}))
const args=lib.arguments.map(a=>{
 const ids=reach([...a.reuses,...a.adds,...a.steps.map(s=>s.by),...lib.resultsIn(a.id).map(r=>r.id)])
 for(const p of lib.phrases)if(p.usedBy.includes(a.id))ids.add(p.id)
 const defs=[...ids].filter(i=>lib.of(i,'phrase')?.word)
 const v={};for(const s of a.steps)v[s.verdict]=(v[s.verdict]??0)+1
 const e={};for(const x of a.endings)e[x.kind]=(e[x.kind]??0)+1
 return {id:a.id,title:a.title,question:a.question,area:lib.get(a.area)?.title??'No area',depth:lib.ancestors(a).length,steps:a.steps.length,
  defs:defs.map(d=>[lib.get(d).word,d]),v,ends:Object.entries(e).sort((x,y)=>y[1]-x[1])[0]?.[0]??null}})
const real={generated:lib.generated,words,args}
writeFileSync(dir+'index.html',readFileSync(dir+'page.html','utf8').replace('/*REAL*/null',JSON.stringify(real).replaceAll('<','\\u003c')))
console.log(args.length,'real arguments,',Object.keys(words).length,'words,',args.filter(a=>!a.defs.length).length,'with no shared word')
