"use strict"
/*
 * Eigene endliche Suche. Jede Verwerfung erhält konkrete Wörter.
 * Die Erzeugung beschränkt sich auf drei Lean-Dateien in diesem Ordner.
 * node VierZertifikat.js --emit
 */
function make(mode){
const dense = mode === "dicht"
const m = dense ? 5 : 4
const root = dense ? [] : [mode]
const pt=[0,1,2,3], bits=Array.from({length:16},(_,i)=>pt.filter(k=>i&(1<<k)))
const raw=Array.from({length:256},(_,i)=>i.toString(4).padStart(4,'0'))
const row = Object.fromEntries(raw.map(f=>[f,[...f].map(Number)]))
const go = Object.fromEntries(raw.map(f=>[f,bits.map(S=>S.reduce((a,x)=>a|1<<row[f][x],0))]))
function cy(f,i){
 let t=i,D=0
 while(!(D&1<<t)){D|=1<<t;t=row[f][t]}
 return t===i&&D!==(1<<i)?D:0
}
const loops=Object.fromEntries(raw.map(f=>[f,pt.map(i=>cy(f,i))]))
const cuts=[]
for(let j=1;j<15;j++)cuts.push({name:'x'+j, key:j, yes:f=>!!(go[f][j]&~j)})
const pairs=[3,5,6,9,10,12]
for(let j=1;j<=63;j++){
 let B=pairs.filter((p,i)=>j>>i&1);cuts.push({name:'p'+j,key:j+16,yes:f=>B.some(S=>!B.includes(go[f][S]))})}
function reject(A){
 if(dense)for(let f of A){
 if(row[f].some((j,i)=>j>i+1))return {type:'jump',f}
 if(loops[f].some(C=>C>0&&C<8))return {type:'internal',f}}
 let queue=[15],path=Array(16).fill(null),single=null
 path[15]=[]
 for(let S of queue){
 let len=path[S].length
 if(len>=(dense?8:5))break
 if(len<=m)for(let f of A)for(let i of pt)if((loops[f][i]&S)===S)
 return {type:'cycle',f,i,path:path[S]}
 if(bits[S].length===1){
 let t=bits[S][0]
 if(len<(dense?5+t:m)) return {type:'one',t,path:path[S]}
 if(single&&len<=m)return {type:'two',t,path:path[S],t2:single.t,path2:single.path}
 single={t,path:path[S]};continue}
 for(let f of A){let T=go[f][S];if(path[T]===null){path[T]=path[S].concat(f);queue.push(T)}}}
 return null
}
const allowed=raw.filter(f=>!reject([...root,f]))
let recs=new Map(),edges=0,total=0
function search(A){
 const key=A.slice().sort().join('-')
 if(recs.has(key))return recs.get(key)
 let still = allowed.filter(f=>!reject([...A,f]))
 let alternatives=cuts.filter(I=>A.every(f=>!I.yes(f))).map(I=>({I,rows:allowed.filter(I.yes),can:still.filter(I.yes)})).sort((a,b)=>a.can.length-b.can.length||a.rows.length-b.rows.length)
 if(!alternatives.length)throw Error('kein Schnitt '+A)
 const {I,rows,can}=alternatives[0]
 const data={A,I,rows,kids:new Map()}
 recs.set(key,data)
 total+=rows.length
 for(let b of can){edges++;data.kids.set(b,search(A.concat(b)))}
 return data
}
let base=search(root)
return {mode,base,allowed,recs,edges,total,root,raw,reject,bits,pt,cuts,row,loops}
}
function generate(mode) {
 const {allowed,recs,edges,total,root,raw,reject,base}=make(mode)
 const dense=mode==="dicht"
 const ns=mode==="0100"?"TafelNull":mode==="0101"?"TafelPaar":"TafelDicht"
 const out=[]
 function line(...a){out.push(a.join(' '))}
 const cell=f=>"⟨"+f.split('').join(',')+"⟩"
 const signed=V=>V.map((f,i)=>"(b"+i+" : A "+cell(f)+")").join(' ')
 const type=dense?"Dense A":"Rules A 4"
 const assumptions=V=>("(u : "+type+") "+signed(V)).trim()
 let id=0,counts={};
 function evidence(V,f) {
   const w=reject(V.concat(f))
   if(!w)throw new Error('fehlender Zeuge '+V+' '+f)
   counts[w.type]=(counts[w.type]||0)+1
   const ref=x=>x===f?'h':"b"+V.indexOf(x)
   const path=l=>l.reduce((s,x)=>"(.step "+s+" "+ref(x)+")",".start")
   switch(w.type){
     case "jump":case "internal":
       return "(by decide : ¬ Legal "+cell(w.f)+") (u.legal "+ref(w.f)+")"
     case "one":
       return "u."+(dense?'late':'one')+" "+path(w.path)+" "+w.t+" rfl (by decide)"
     case "two":
       return "u.two "+path(w.path)+" "+path(w.path2)+" "+w.t+" "+w.t2+" rfl rfl (by decide) (by decide) (by decide)"
     case "cycle":
       return "u.cyc "+path(w.path)+" "+ref(w.f)+" "+w.i+" (by decide) (by decide)"
     default:throw new Error(String(w.type))
   }
 }
 line("import VierRegeln")
 line("")
 line("/-!")
 line("Konkrete Ausschlusszeugen für "+mode+", erzeugt mit VierZertifikat.js.")
 line("Die Beweise verwenden die gewöhnliche Lean-Kernelprüfung.")
 line("Alle endlichen Auswertungen laufen im Kernel.")
 line("-/")
 line("namespace VierRegeln."+ns)
 line("variable {A : Row → Prop}")
 line("")
 line("def choices : List Row :=")
 for(let i=0;i<allowed.length;i+=6)line((i===0?"  [":"   ")+allowed.slice(i,i+6).map(cell).join(",")+(i+6>=allowed.length?"]":","))
 line("")
 const params=dense?"u":"u b0"
 for(let i=0;i<4;i++)for(let j=0;j<4;j++) {
   let ij=String(i)+j
   const mark=out.length
   line("private theorem rows"+ij+" "+assumptions(root)+" (k l : I)")
   line("    (h : A ⟨"+i+","+j+",k,l⟩) : (⟨"+i+","+j+",k,l⟩ : Row) ∈ choices := by")
   line("  revert h l k")
   line("  apply all4 <;> apply all4 <;> intro h")
   for(let f of raw.filter(x=>x.startsWith(ij))) {
     if(allowed.includes(f))line("  · decide")
     else line("  · exact ("+evidence(root,f)+").elim")
   }
   const body=out.slice(mark+1).join("\n")
   if(!body.includes("u."))out[mark]=out[mark].replace("(u :","(_u :")
   if(!body.includes("b0"))out[mark]=out[mark].replace("(b0 :","(_b0 :")
   line("")
 }
 line("theorem entries "+assumptions(root)+" : Listed A choices := by")
 line("  rintro ⟨i,j,k,l⟩")
 line("  revert l k j i")
 line("  apply all4 <;> apply all4")
 for(let i=0;i<4;i++)for(let j=0;j<4;j++)line("  · exact rows"+i+j+" "+params)
 line("")
 function prove(node) {
   if(node.lemma)return node.lemma
   for(let child of node.kids.values())prove(child)
   const lemma=node===base?"impossible":"branch"+String(++id).padStart(3,'0')
   node.lemma=lemma
   const mark=out.length
   line((node===base?"":"private ")+"theorem "+lemma+" "+assumptions(node.A)+" : False := by")
   line("  apply u.cut (entries "+params+") ."+node.I.name)
   if(!node.rows.length)line("  exact True.intro")
   else {
     line("  exact ⟨")
     for(let f of node.rows){
       const child=node.kids.get(f)
       const proof=child?child.lemma+" u "+child.A.map(g=>g===f?"h":"b"+node.A.indexOf(g)).join(' '):evidence(node.A,f)
       line("    fun h => "+proof+",")
     }
     line("    True.intro⟩")
   }
   line("")
   const body=out.slice(mark+1).join("\n")
   node.A.forEach((f,i)=>{
     if(!body.includes("b"+i))out[mark]=out[mark].replace("(b"+i+" :","(_b"+i+" :")
   })
   return lemma
 }
 prove(base)
 line("end VierRegeln."+ns)
 line("")
 let file=ns+".lean"
 console.log(JSON.stringify({mode,file,choices:allowed.length,nodes:recs.size,edges,tests:total,counts,lines:out.length}))
 if(process.argv.includes("--emit"))require("fs").writeFileSync(require("path").join(__dirname,file),out.join("\n"),"utf8")
}
for(const mode of ["0100","0101","dicht"])generate(mode)

