const fs=require('fs'),zlib=require('zlib'),path=require('path');const R=process.argv[2]+'/',O=process.argv[3]+'/';
const GZ=[[31.2198,34.2654],[31.2437,34.31],[31.2932,34.3675],[31.3604,34.3652],[31.3929,34.3949],[31.4309,34.4560],[31.4944,34.5140],[31.5254,34.5486],[31.5363,34.5628],[31.5561,34.5458],[31.5933,34.5115],[31.5956,34.4885],[31.60,34.40],[31.40,34.10],[31.3233,34.2188]];
const pip=(la,lo)=>{if(la<31.2||la>31.61||lo>34.57)return false;let c=false;for(let i=0,j=GZ.length-1;i<GZ.length;j=i++){const[a,b]=GZ[i],[d,e]=GZ[j];if((a>la)!==(d>la)&&lo<(e-b)*(la-a)/(d-a)+b)c=!c}return c};
const rd=f=>JSON.parse(fs.readFileSync(R+f)),wr=(f,d)=>fs.writeFileSync(O+f,JSON.stringify(d));
const dec=s=>{const a=[];let i=0,la=0,lo=0;while(i<s.length){for(let k=0;k<2;k++){let sh=0,v=0,b;do{b=s.charCodeAt(i++)-63;v|=(b&31)<<sh;sh+=5}while(b>=32);const d=(v&1)?~(v>>1):(v>>1);if(!k)la+=d;else lo+=d}a.push([la,lo])}return a};
const en1=d=>{let v=d<0?~(d<<1):d<<1,s='';while(v>=32){s+=String.fromCharCode((32|(v&31))+63);v>>=5}return s+String.fromCharCode(v+63)};
const enc=p=>{let s='',a=0,b=0;for(const[x,y]of p){s+=en1(x-a)+en1(y-b);a=x;b=y}return s};
fs.rmSync(O,{recursive:true,force:true});fs.mkdirSync(O+'bt',{recursive:true});
const runs=pts=>{const out=[];let c=[];for(const q of pts){if(pip(q[0]/1e5,q[1]/1e5)){if(c.length>1)out.push(c);c=[]}else c.push(q)}if(c.length>1)out.push(c);return out};
for(const f of['main','local','tracks']){const o=[];let cut=0;for(const r of rd(f+'.json')){const p=dec(r[6]);const rs=runs(p);if(rs.length===1&&rs[0].length===p.length)o.push(r);else{cut++;for(const q of rs)o.push([...r.slice(0,6),enc(q)])}}wr(f+'.json',o);console.log(f,o.length,'touched',cut)}
{let cut=0;const o=rd('areas.json').filter(r=>{if(r[0]==='S')return true;const p=dec(r[6]);const n=p.filter(q=>pip(q[0]/1e5,q[1]/1e5)).length;if(n*2>p.length){cut++;return false}return true});wr('areas.json',o);console.log('areas cut',cut)}
{const L=rd('lines.json');L.border=L.border.filter((_,i)=>![2,3,5,6].includes(i));for(const k in L){if(k==='border')continue;const o=[];for(const l of L[k]){const p=[];for(let i=0;i<l.length;i+=2)p.push(i?[l[0]+l[i],l[1]+l[i+1]]:[l[0],l[1]]);for(const q of runs(p)){const a=[q[0][0],q[0][1]];for(let i=1;i<q.length;i++)a.push(q[i][0]-q[0][0],q[i][1]-q[0][1]);o.push(a)}}console.log(k,L[k].length,'->',o.length);L[k]=o}wr('lines.json',L)}
wr('places.json',rd('places.json').filter(p=>!pip(p[2],p[3])));
{const s=rd('shelters.json'),o=s.filter(p=>!pip(p[0],p[1]));console.log('shelters',s.length,o.length);wr('shelters.json',o)}
fs.copyFileSync(R+'names.json',O+'names.json');
const BI={};let bc=0;for(const f of fs.readdirSync(R+'bt')){if(f==='index.json')continue;const a=rd('bt/'+f),o=a.filter(r=>!pip(r[1][0]/1e5,r[1][1]/1e5));bc+=a.length-o.length;if(o.length){wr('bt/'+f,o);BI[f.replace('.json','')]=1}}wr('bt/index.json',BI);console.log('buildings cut',bc,'tiles',Object.keys(BI).length);
{const b=zlib.gunzipSync(Buffer.from(fs.readFileSync(R+'engine.txt','latin1'),'base64'));const ab=b.buffer.slice(b.byteOffset,b.byteOffset+b.length);const[N,E]=new Uint32Array(ab,0,2);let o=24;const tk=(T,n)=>{const a=new T(ab,o,n);o+=Math.ceil(n*T.BYTES_PER_ELEMENT/4)*4;return a};
const la=tk(Int32Array,N),lo=tk(Int32Array,N);tk(Uint8Array,N);const ea=tk(Uint32Array,E),eb=tk(Uint32Array,E);tk(Uint16Array,E);tk(Uint8Array,E);const fl=tk(Uint8Array,E);let c=0;
for(let e=0;e<E;e++)if(pip(la[ea[e]]/1e5,lo[ea[e]]/1e5)||pip(la[eb[e]]/1e5,lo[eb[e]]/1e5)){fl[e]|=12;c++}
fs.writeFileSync(O+'engine.bin',zlib.gzipSync(Buffer.from(ab),{level:9}));console.log('edges blocked',c)}
fs.writeFileSync(O+'walk.bin',zlib.gzipSync(Buffer.from(fs.readFileSync(R+'walk.txt','latin1'),'base64'),{level:9}));
