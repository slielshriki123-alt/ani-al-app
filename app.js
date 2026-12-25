(()=>{
'use strict';
const $=id=>document.getElementById(id);
const cv=$('map'),cx=cv.getContext('2d');
const VEH=[['car','רכב'],['moto','אופנוע'],['scoot','קטנוע / טוסטוס'],['bike','אופניים'],['rzr','רייזר'],['atv','טרקטורון']];
const VNAME={car:'רכב',moto:'אופנוע',scoot:'קטנוע',bike:'אופניים',rzr:'רייזר',atv:'טרקטורון'};
const ic=p=>'<svg viewBox="0 0 48 48" fill="none" stroke="currentColor" stroke-width="3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">'+p+'</svg>';
const VICO={
 car:ic('<path d="M5 31v-6l5-2 5-9h16l7 9 5 2v6h-4M17 31h14M5 31h2"/><circle cx="12" cy="32" r="4.5"/><circle cx="36" cy="32" r="4.5"/><path d="M12 23h24M24 14v9"/>'),
 moto:ic('<circle cx="10" cy="33" r="7"/><circle cx="38" cy="33" r="7"/><path d="M10 33l8-11h11l9 11M18 22l8 11h-8M29 22l-3-8h6M8 20h9"/>'),
 scoot:ic('<circle cx="11" cy="35" r="5"/><circle cx="37" cy="35" r="5"/><path d="M16 35h13c0-7 3-9 6-11l-4-14h-5M7 28c0-4 3-6 7-6h8v7M9 18h11"/>'),
 bike:ic('<circle cx="11" cy="32" r="8"/><circle cx="37" cy="32" r="8"/><path d="M11 32l7-14h14l5 14M18 18l6 14 8-14M24 32H11M30 12h4l-2 6M15 15h6"/>'),
 rzr:ic('<circle cx="11" cy="33" r="6"/><circle cx="37" cy="33" r="6"/><path d="M17 33h14M5 27l4-5h9l4-11h13l3 11 5 3v3M18 22h20M22 11l5 11"/>'),
 atv:ic('<circle cx="11" cy="33" r="7"/><circle cx="37" cy="33" r="7"/><path d="M18 33h12M5 23c5-3 10-2 13 2h10c3-4 8-6 14-3M18 25l-3-6h11M28 25l3-12h5M29 14l-4-1"/>')};
const LAY=[['legal','איפה מותר לי'],['trails','דרכי שטח ושבילים'],['local','רחובות מקומיים']];
const ls={get(k,d){try{const v=localStorage.getItem('anial.'+k);return v==null?d:JSON.parse(v)}catch(e){return d}},set(k,v){try{v==null?localStorage.removeItem('anial.'+k):localStorage.setItem('anial.'+k,JSON.stringify(v))}catch(e){}}};
const saved=ls.get('veh',null);
const st={veh:VNAME[saved]?saved:'car',alarm:false,lay:{legal:true,trails:true,local:true,shel:false},x:.5,y:.5,z:11,dpr:1,w:0,h:0,pin:null,me:null,mute:ls.get('mute',false)};
const mx=lon=>(lon+180)/360, my=lat=>{const s=Math.sin(lat*Math.PI/180);return .5-Math.log((1+s)/(1-s))/(4*Math.PI)};
const ilon=x=>x*360-180, ilat=y=>{const n=Math.PI-2*Math.PI*y;return 180/Math.PI*Math.atan(.5*(Math.exp(n)-Math.exp(-n)))};
{const v=ls.get('view',null)||[32.08,34.82,11];st.x=mx(v[1]);st.y=my(v[0]);st.z=v[2]}
const meters=(ax,ay,bx,by)=>{const k=40075016*Math.cos(ilat((ay+by)/2)*Math.PI/180);return Math.hypot((bx-ax)*k,(by-ay)*k)};
const inIsrael=(la,lo)=>la>29.4&&la<33.45&&lo>34.15&&lo<35.95;

/* ---------- data ---------- */
let SH=[],PL=[];const G={}; // group -> {n,cls[],name[],ref[],ow[],flag[],ms[],off:Uint32Array,xy:Float32Array,bb:Float32Array}
function decode(rows){
  let tot=0;const dec=rows.map(r=>{const s=r[6];const a=[];let i=0,la=0,lo=0;
    while(i<s.length){for(let k=0;k<2;k++){let sh=0,v=0,b;do{b=s.charCodeAt(i++)-63;v|=(b&31)<<sh;sh+=5}while(b>=32);
      const d=(v&1)?~(v>>1):(v>>1);if(k==0)la+=d;else lo+=d}
      a.push(mx(lo/1e5),my(la/1e5))}
    tot+=a.length/2;return a});
  const n=rows.length,off=new Uint32Array(n+1),xy=new Float32Array(tot*2),bb=new Float32Array(n*4);let p=0;
  dec.forEach((a,i)=>{off[i]=p;let x0=9,y0=9,x1=-1,y1=-1;
    for(let j=0;j<a.length;j+=2){xy[(p)*2]=a[j];xy[p*2+1]=a[j+1];p++;
      if(a[j]<x0)x0=a[j];if(a[j]>x1)x1=a[j];if(a[j+1]<y0)y0=a[j+1];if(a[j+1]>y1)y1=a[j+1]}
    bb.set([x0,y0,x1,y1],i*4)});
  off[n]=p;
  return{n,cls:rows.map(r=>r[0]),name:rows.map(r=>r[1]),ref:rows.map(r=>r[2]),ow:rows.map(r=>r[3]),flag:rows.map(r=>r[4]),ms:rows.map(r=>r[5]),off,xy,bb};
}
async function getJSON(u,cb){
  const r=await fetch(u);if(!r.ok)throw Error(u+' '+r.status);const L=r.headers.get('content-encoding')?0:+r.headers.get('content-length')||0;const rd=r.body.getReader();const ch=[];let got=0;
  for(;;){const{done,value}=await rd.read();if(done)break;ch.push(value);got+=value.length;cb&&cb(got,L)}
  const buf=new Uint8Array(got);let o=0;for(const c of ch){buf.set(c,o);o+=c.length}
  return JSON.parse(new TextDecoder().decode(buf));
}
const FILES=[['main','data/main.json',4016191],['areas','data/areas.json',2463271],['tracks','data/tracks.json',2969806],['local','data/local.json',6439967]];
let CAM=[],camInfo=null;
async function load(){
  for(const[g,u,size] of FILES){
    const rows=await getJSON(u,a=>{if(g==='main')$('lb').style.width=Math.min(100,a/size*100)+'%'});
    G[g]=decode(rows);SI=null;
    if(g==='main')$('load').hidden=true;
    dirty();
  }
  const opt=async f=>{try{await f()}catch(e){console.warn(e)}dirty()};
  await opt(async()=>{PL=await getJSON('data/places.json');PLs=null;SI=null});
  await opt(async()=>{SH=await getJSON('data/shelters.json')});
  await opt(async()=>{const c=await getJSON('data/cameras.json');CAM=c.cams||[];camInfo=c;dirty()});
  await opt(async()=>{BI=await getJSON('data/bt/index.json')});
  await opt(async()=>{const L=await getJSON('data/lines.json');LN={};for(const k in L)LN[k]=L[k].map(d=>{const n=d.length/2,x=new Float32Array(n),y=new Float32Array(n);let x0=1,x1=0,y0=1,y1=0;
    for(let i=0;i<n;i++){const a=i?d[0]+d[2*i]:d[0],b=i?d[1]+d[2*i+1]:d[1];x[i]=mx(b/1e5);y[i]=my(a/1e5);if(x[i]<x0)x0=x[i];if(x[i]>x1)x1=x[i];if(y[i]<y0)y0=y[i];if(y[i]>y1)y1=y[i]}return{x,y,x0,x1,y0,y1}})});
  call('engine').catch(()=>{});
}

/* ---------- worker (route calculation runs off the screen thread) ---------- */
let WK=null,cid=0;const wait=new Map();
function call(op,...args){
  if(!WK){WK=new Worker('router.js');WK.onmessage=e=>{const p=wait.get(e.data.id);if(!p)return;wait.delete(e.data.id);e.data.err?p[1](Error(e.data.err)):p[0](e.data.ok)};
    WK.onerror=e=>{for(const p of wait.values())p[1](Error('worker'));wait.clear();WK=null}}
  return new Promise((a,b)=>{const id=++cid;wait.set(id,[a,b]);WK.postMessage({id,op,args})})}

let LN=null;
function drawLines(ox,oy,s,vx0,vx1,vy0,vy1){
  if(!LN)return;const z=st.z;
  const pass=(arr,col,w,dash)=>{if(!arr)return;cx.beginPath();for(const l of arr){if(l.x1<vx0||l.x0>vx1||l.y1<vy0||l.y0>vy1)continue;
    if((l.x1-l.x0)*s<3&&(l.y1-l.y0)*s<3)continue;
    cx.moveTo(ox+l.x[0]*s,oy+l.y[0]*s);for(let i=1;i<l.x.length;i++)cx.lineTo(ox+l.x[i]*s,oy+l.y[i]*s)}
    cx.strokeStyle=col;cx.lineWidth=w;cx.setLineDash(dash||[]);cx.stroke();cx.setLineDash([])};
  cx.lineCap='round';cx.lineJoin='round';
  if(z>=11.5)pass(LN.stream,COL.sea,z>14?2:1.2);
  pass(LN.river,COL.sea,Math.max(1.5,Math.min(5,(z-8)*.7)));
  if(z>=9){const w=Math.max(1.4,Math.min(3.4,(z-8)*.5));pass(LN.rail,'#A9AEC0',w);pass(LN.rail,'#FFFFFF',w*.5,[w*2.2,w*2.2]);pass(LN.tram,'#A9AEC0',w)}
  pass(LN.border,'#8C86B8',1.6,[8,5])}
let BL=[],BI=null;const BT={};
function decodeTile(rows){return rows.map((r,k)=>{const d=r[1],n=d.length/2,x=new Float32Array(n),y=new Float32Array(n);
    let la=d[0],lo=d[1],x0=1,x1=0,y0=1,y1=0;for(let i=0;i<n;i++){const a=i?la+d[2*i]:la,b=i?lo+d[2*i+1]:lo;x[i]=mx(b/1e5);y[i]=my(a/1e5);
      if(x[i]<x0)x0=x[i];if(x[i]>x1)x1=x[i];if(y[i]<y0)y0=y[i];if(y[i]>y1)y1=y[i]}
    return{x,y,h:r[0]||(6+(k*7919%13)),x0,x1,y0,y1}})}
function needTiles(vx0,vx1,vy0,vy1){
  if(!BI)return;
  const la1=ilat(vy0),la0=ilat(vy1),lo0=ilon(vx0),lo1=ilon(vx1);
  for(let a=Math.floor(la0/.1);a<=Math.floor(la1/.1);a++)for(let b=Math.floor(lo0/.1);b<=Math.floor(lo1/.1);b++){
    const k=a+'_'+b;if(!BI[k]||BT[k])continue;BT[k]=1;
    fetch('data/bt/'+k+'.json').then(r=>r.json()).then(rows=>{BT[k]=decodeTile(rows);BL=Object.values(BT).filter(t=>t!==1).flat();dirty()}).catch(()=>{delete BT[k]})}}
function drawBuildings(ox,oy,s,vx0,vx1,vy0,vy1,nv){
  if(st.z<15.2)return;needTiles(vx0,vx1,vy0,vy1);if(!BL.length)return;
  const dark=(document.documentElement.dataset.theme==='dark')||(!document.documentElement.dataset.theme&&matchMedia('(prefers-color-scheme: dark)').matches);
  const B=window.__bc;const C=(B&&B[0])?{w1:B[0],w2:B[1],r:B[2],l:B[3]}:dark?{w1:'#212836',w2:'#2a3344',r:'#364154',l:'#455168'}:{w1:'#d6d0c6',w2:'#c8c1b5',r:'#ece8e0',l:'#b7b0a3'};
  const vis=[];for(const b of BL){if(b.x1<vx0||b.x0>vx1||b.y1<vy0||b.y0>vy1)continue;vis.push(b)}
  if(vis.length>5000)vis.length=5000;
  const ph=nv?nv.phi:0,ux=Math.sin(ph),uy=-Math.cos(ph);
  const ppm=s/(40075016*Math.cos(ilat(st.y)*Math.PI/180))*(nv?1:0);
  if(nv)vis.sort((a,b)=>(a.x0+a.x1)*ux/2+(a.y0+a.y1)*uy/2-((b.x0+b.x1)*ux/2+(b.y0+b.y1)*uy/2)<0?1:-1);
  cx.lineJoin='round';cx.lineWidth=1;
  for(const b of vis){const n=b.x.length,e=Math.min(b.h,30)*ppm*.55,dx=ux*e,dy=uy*e;
    if(nv&&e>.6){const cph=Math.cos(ph),sph=Math.sin(ph),sx=5*cph-6*sph,sy=5*sph+6*cph;cx.fillStyle=dark?'rgba(0,0,0,.28)':'rgba(70,60,150,.11)';cx.beginPath();for(let i=0;i<n;i++){const X=ox+b.x[i]*s+sx,Y=oy+b.y[i]*s+sy;i?cx.lineTo(X,Y):cx.moveTo(X,Y)}cx.closePath();cx.fill()}
    if(e>.8){cx.strokeStyle=C.l;
      for(let i=0;i<n;i++){const j=(i+1)%n,X0=ox+b.x[i]*s,Y0=oy+b.y[i]*s,X1=ox+b.x[j]*s,Y1=oy+b.y[j]*s;
        const cross=(X1-X0)*dy-(Y1-Y0)*dx;if(cross<0)continue;
        cx.beginPath();cx.moveTo(X0,Y0);cx.lineTo(X1,Y1);cx.lineTo(X1+dx,Y1+dy);cx.lineTo(X0+dx,Y0+dy);cx.closePath();
        cx.fillStyle=((i&1)?C.w1:C.w2);cx.fill();cx.stroke()}}
    cx.beginPath();for(let i=0;i<n;i++){const X=ox+b.x[i]*s+dx,Y=oy+b.y[i]*s+dy;i?cx.lineTo(X,Y):cx.moveTo(X,Y)}cx.closePath();
    cx.fillStyle=C.r;cx.fill();cx.strokeStyle=C.l;cx.stroke()}}
/* ---------- styles ---------- */
const W={m:5.2,M:3.6,t:4.8,T:3.4,p:4.2,P:3.2,s:3.6,S:2.8,e:3,E:2.4,u:2.4,r:2.2,l:1.8,o:2,d:1.6,k:1.7,h:1.2,c:1.2,f:1,b:2,z:2};
const MINZ={m:5,M:9,t:5,T:9,p:7.5,P:10,s:9,S:11,e:10.5,E:12,u:12.5,r:12.5,l:13,o:13,d:13.5,k:12.5,h:13,c:13,f:13.5,b:11,z:11};
const MAIN='mMtTpPsSeE';
let COL={};
function readCols(){const s=getComputedStyle(document.documentElement);const g=n=>s.getPropertyValue(n).trim();window.__bc=['--bw1','--bw2','--br','--bl'].map(g);
  COL={S:g('--sea'),W:g('--sea'),P:g('--park'),U:g('--urban'),land:g('--land'),road:g('--road'),casing:g('--casing'),minor:g('--minor'),trail:g('--trail'),no:g('--no'),tree:g('--tree'),accent:g('--accent'),route:g('--route'),mint:g('--mint'),
    tr:['',g('--t-ok'),g('--t-slow'),g('--t-bad'),g('--t-jam')],ink:g('--ink2')}}

/* ---------- legality (derived from OSM tags, demo rules) ---------- */
// returns 0 ok, 1 forbidden, 2 off-road suited
function legal(G_,i,veh){
  const c=G_.cls[i];
  if(G_.flag[i])return 1;
  if(c==='m'||c==='M')return veh==='car'||veh==='moto'?0:1;
  if((c==='t'||c==='T')&&(veh==='rzr'||veh==='atv'))return 1;
  if('khcfzb'.includes(c)){
    if(c==='k')return (veh==='rzr'||veh==='atv'||veh==='bike'||veh==='moto')?2:(veh==='car'?3:1);
    return veh==='bike'?2:1;
  }
  return 0;
}
/* ---------- drawing ---------- */
let need=true;const dirty=()=>{need=true};
function resize(){const r={width:cv.clientWidth,height:cv.clientHeight};st.dpr=Math.min(2,devicePixelRatio||1);st.w=r.width;st.h=r.height;
  cv.width=r.width*st.dpr;cv.height=r.height*st.dpr;const sh=(st.nav?document.querySelector('.nbot'):$('sheet')).offsetHeight;document.documentElement.style.setProperty('--sheet',sh+'px');dirty()}
const scale=()=>256*Math.pow(2,st.z);
function draw(){
  need=false;const LG=st.lay.legal&&!st.route&&!st.nav;const s=scale(),dpr=st.dpr;
  cx.setTransform(dpr,0,0,dpr,0,0);cx.fillStyle=COL.land;cx.fillRect(0,0,st.w,st.h);
  const ox=st.w/2-st.x*s,oy=st.h/2-st.y*s;
  const nv=st.nav,pd=nv?Math.max(st.w,st.h)*.9:0;
  const vx0=(0-pd-ox)/s,vx1=(st.w+pd-ox)/s,vy0=(0-pd-oy)/s,vy1=(st.h+pd-oy)/s;
  if(nv){cx.save();cx.translate(st.w/2,st.h/2);cx.rotate(-nv.phi);cx.translate(-st.w/2,-st.h/2);cx.fillStyle=COL.land;cx.fillRect(-st.w*2,-st.h*2,5*st.w,5*st.h)}
  const zs=Math.max(.55,Math.min(2.4,.45+(st.z-8)*.2));
  cx.lineCap='round';cx.lineJoin='round';
  const batches=new Map();
  const add=(key,w,col,g,i,dash)=>{let b=batches.get(key);if(!b){b={w,col,dash,items:[]};batches.set(key,b)}b.items.push(g,i)};
  const A=G.areas;
  if(A){const P={S:new Path2D(),U:new Path2D(),P:new Path2D(),W:new Path2D()};const bb=A.bb;
    for(let i=0;i<A.n;i++){const c=A.cls[i];
      if(bb[i*4+2]<vx0||bb[i*4]>vx1||bb[i*4+3]<vy0||bb[i*4+1]>vy1)continue;
      if(c==='U'&&st.z<9||c==='P'&&st.z<8.5)continue;
      if((bb[i*4+2]-bb[i*4])*s<2.5&&(bb[i*4+3]-bb[i*4+1])*s<2.5)continue;
      const pa=P[c];const a0=A.off[i],e0=A.off[i+1];
      pa.moveTo(ox+A.xy[a0*2]*s,oy+A.xy[a0*2+1]*s);for(let j=a0+1;j<e0;j++)pa.lineTo(ox+A.xy[j*2]*s,oy+A.xy[j*2+1]*s);pa.closePath()}
    for(const c of['S','U','P','W']){cx.fillStyle=COL[c];cx.fill(P[c])}
    if(st.z>=15.3){const step=15/s;
      for(let i=0;i<A.n;i++){if(A.cls[i]!=='P')continue;
        const x0=bb[i*4],y0=bb[i*4+1],x1=bb[i*4+2],y1=bb[i*4+3];
        if(x1<vx0||x0>vx1||y1<vy0||y0>vy1||(x1-x0)*s>1400)continue;
        const a0=A.off[i],e0=A.off[i+1];let cnt=0;
        for(let gy=Math.max(y0,vy0);gy<Math.min(y1,vy1)&&cnt<260;gy+=step)for(let gx=Math.max(x0,vx0);gx<Math.min(x1,vx1)&&cnt<260;gx+=step){
          const h=((Math.floor(gx*1e6)*73856093)^(Math.floor(gy*1e6)*19349663))>>>0,jx=gx+((h&255)/255-.5)*step*.8,jy=gy+(((h>>8)&255)/255-.5)*step*.8;
          if((h>>16)%100>62)continue;
          let ins=false;for(let j=a0,k=e0-1;j<e0;k=j++){const xj=A.xy[j*2],yj=A.xy[j*2+1],xk=A.xy[k*2],yk=A.xy[k*2+1];
            if((yj>jy)!==(yk>jy)&&jx<(xk-xj)*(jy-yj)/(yk-yj)+xj)ins=!ins}
          if(!ins)continue;cnt++;const X=ox+jx*s,Y=oy+jy*s,r=4+((h>>20)&3);
          cx.fillStyle='rgba(60,110,40,.18)';cx.beginPath();cx.arc(X+1.5,Y+2,r,0,7);cx.fill();
          cx.fillStyle=COL.tree||'#8CCB5E';cx.beginPath();cx.arc(X,Y,r,0,7);cx.fill()}}}}
  const groups=[['local',st.lay.local],['tracks',st.lay.trails],['main',true]];
  const pxmin=.8/s;
  for(const[gn,on] of groups){
    const g=G[gn];if(!g||!on)continue;
    for(let i=0;i<g.n;i++){
      const c=g.cls[i];if(st.z<MINZ[c])continue;
      const b=g.bb;if(b[i*4+2]<vx0||b[i*4]>vx1||b[i*4+3]<vy0||b[i*4+1]>vy1)continue;
      if(b[i*4+2]-b[i*4]<pxmin&&b[i*4+3]-b[i*4+1]<pxmin)continue;
      let w=W[c]*zs;
      if(gn==='main'){
        let col=COL.road;
        add('R'+w+col,w,col,g,i);
        if(LG&&st.veh!=='car'||LG&&g.flag[i]){const L=legal(g,i,st.veh);if(L===1||(st.veh==='bike'&&'tTpP'.includes(c)))add('N'+w,Math.max(2,w*.55),COL.no,g,i,true)}
      }else if(gn==='tracks'){
        const L=legal(g,i,st.veh);
        let col=COL.trail;if(LG){if(L===2)col=COL.mint;else if(L===1)col=COL.no;}
        add('K'+w+col+L,w,col,g,i,true);
      }else{
        let col=COL.minor;
        if(LG&&st.veh==='bike'&&!g.flag[i])col=COL.mint;
        add('L'+w+col,w,col,g,i);
        if(LG&&g.flag[i])add('Lf'+w,Math.max(1.2,w*.6),COL.no,g,i,true);
      }
    }
  }
  // casing for roads then fills: collect by pass order
  const order=['L','Lf','K','R','N'];
  const keys=[...batches.keys()];
  const stroke=(b,wExtra,col)=>{
    cx.beginPath();const g2=b.items;
    for(let q=0;q<g2.length;q+=2){const g=g2[q],i=g2[q+1];
      let a=g.off[i],e=g.off[i+1];
      cx.moveTo(ox+g.xy[a*2]*s,oy+g.xy[a*2+1]*s);
      for(let j=a+1;j<e;j++)cx.lineTo(ox+g.xy[j*2]*s,oy+g.xy[j*2+1]*s)}
    cx.lineWidth=b.w+wExtra;cx.strokeStyle=col;cx.setLineDash(b.dash?[b.w*2.2,b.w*1.6]:[]);cx.stroke()};
  // minor streets casing-free; main: casing pass first
  for(const o of order){
    for(const k of keys){if(!(k.startsWith(o)&&(k[o.length]===undefined||/[0-9]/.test(k[o.length]))))continue;
      const b=batches.get(k);
      if(o==='R')stroke(b,2.2,COL.casing);
    }
    for(const k of keys){if(!(k.startsWith(o)&&(k[o.length]===undefined||/[0-9]/.test(k[o.length]))))continue;
      const b=batches.get(k);stroke(b,0,b.col)}
  }
  cx.setLineDash([]);
  drawLines(ox,oy,s,vx0,vx1,vy0,vy1);
  drawBuildings(ox,oy,s,vx0,vx1,vy0,vy1,nv);
  if((st.alarm||st.lay.shel&&st.z>=11)&&SH.length){const rr=Math.max(4,Math.min(9,(st.z-9)*1.6));
    for(const q of SH){const px=ox+mx(q[1])*s,py=oy+my(q[0])*s;if(px<-10||py<-10||px>st.w+10||py>st.h+10)continue;
      cx.fillStyle=COL.mint;cx.strokeStyle='#fff';cx.lineWidth=2;cx.beginPath();cx.arc(px,py,rr,0,7);cx.fill();cx.stroke();
      cx.fillStyle='#fff';cx.fillRect(px-rr*.18,py-rr*.5,rr*.36,rr);cx.fillRect(px-rr*.5,py-rr*.18,rr,rr*.36)}}
  if(st.route&&!nv){const R=st.route;cx.setLineDash([]);cx.lineCap='round';cx.beginPath();
    for(let q=0;q<R.px.length;q++){const X=ox+R.px[q]*s,Y=oy+R.py[q]*s;q?cx.lineTo(X,Y):cx.moveTo(X,Y)}
    cx.strokeStyle='#fff';cx.lineWidth=10;cx.stroke();cx.strokeStyle='#2E4BD8';cx.lineWidth=6;cx.stroke()}
  drawCams(ox,oy,s,nv);
  if(!nv)drawPlaces(ox,oy,s);
  if(st.z>=13.2&&!nv)drawLabels(ox,oy,s);
  // pin
  if(st.me&&!nv){const X=ox+st.me.x*s,Y=oy+st.me.y*s;cx.beginPath();cx.arc(X,Y,Math.max(8,Math.min(60,st.me.acc*s/(40075016*Math.cos(st.me.lat*Math.PI/180)))),0,6.283);cx.fillStyle='rgba(91,61,245,.16)';cx.fill();
    cx.beginPath();cx.arc(X,Y,8,0,6.283);cx.fillStyle='#2E4BD8';cx.fill();cx.lineWidth=3;cx.strokeStyle='#fff';cx.stroke()}
  if(st.pin){const px=ox+st.pin.x*s,py=oy+st.pin.y*s;
    cx.fillStyle='#2E4BD8';cx.strokeStyle='#fff';cx.lineWidth=3;cx.beginPath();cx.arc(px,py,9,0,7);cx.fill();cx.stroke();
    cx.fillStyle='#18C79A';cx.beginPath();cx.arc(px,py,3.5,0,7);cx.fill()}
  if(nv){
    const ux=ox+st.x*s,uy=oy+st.y*s,tx=ox+nv.tx*s,ty=oy+nv.ty*s;
    cx.setLineDash([]);cx.lineCap='round';
    cx.beginPath();cx.moveTo(nv.sx!=null?ox+nv.sx*s:ux,nv.sy!=null?oy+nv.sy*s:uy);
    if(nv.R){for(let q=nv.R.idx+1;q<nv.R.px.length;q++)cx.lineTo(ox+nv.R.px[q]*s,oy+nv.R.py[q]*s)}else cx.lineTo(tx,ty);
    cx.strokeStyle='#fff';cx.lineWidth=13;cx.stroke();
    cx.strokeStyle=COL.route||COL.mint;cx.lineWidth=8;cx.stroke();
    {const rc=COL.route||COL.mint;cx.shadowColor='rgba(40,30,120,.35)';cx.shadowBlur=12;cx.shadowOffsetY=5;cx.fillStyle=rc;cx.strokeStyle='#fff';cx.lineWidth=3;cx.beginPath();cx.arc(tx,ty-26,19,0,7);cx.fill();cx.stroke();cx.beginPath();cx.moveTo(tx-8,ty-14);cx.lineTo(tx,ty);cx.lineTo(tx+8,ty-14);cx.fill();cx.shadowColor='transparent';cx.fillStyle='#fff';cx.beginPath();cx.arc(tx,ty-26,7,0,7);cx.fill()}
    if(st.z>=14.5)drawLabels(ox,oy,s);
    cx.restore();
    const px=st.w/2,py=st.h/2;
    const ac=COL.accent||'#5B3DF5';
    const bm=cx.createLinearGradient(px,py-110,px,py);bm.addColorStop(0,'rgba(91,61,245,0)');bm.addColorStop(1,'rgba(91,61,245,.28)');
    cx.fillStyle=bm;cx.beginPath();cx.moveTo(px,py);cx.lineTo(px-46,py-110);cx.lineTo(px+46,py-110);cx.closePath();cx.fill();
    cx.fillStyle='rgba(91,61,245,.14)';cx.beginPath();cx.arc(px,py,34,0,7);cx.fill();
    cx.shadowColor='rgba(10,20,60,.35)';cx.shadowBlur=14;cx.shadowOffsetY=4;
    cx.fillStyle='#fff';cx.beginPath();cx.arc(px,py,19,0,7);cx.fill();cx.shadowColor='transparent';
    const g2=cx.createLinearGradient(px,py-15,px,py+15);g2.addColorStop(0,'#5B7BFF');g2.addColorStop(1,ac);
    cx.fillStyle=g2;cx.beginPath();cx.arc(px,py,15,0,7);cx.fill();
    cx.fillStyle='#fff';cx.lineJoin='round';cx.lineCap='round';cx.beginPath();cx.moveTo(px,py-8);cx.lineTo(px+6.5,py+6);cx.lineTo(px,py+2.5);cx.lineTo(px-6.5,py+6);cx.closePath();cx.fill();cx.strokeStyle='#fff';cx.lineWidth=1.6;cx.stroke()}
}
let PLs=null;
function drawPlaces(ox,oy,s){
  if(!PL.length)return;const z=st.z,used=[];
  const halo=getComputedStyle(document.documentElement).getPropertyValue('--card').trim()||'#fff';
  cx.textAlign='center';cx.textBaseline='middle';cx.lineJoin='round';
  const ord=PLs||(PLs=PL.slice().sort((a,b)=>({c:0,t:1,v:2,s:3}[a[0]]-{c:0,t:1,v:2,s:3}[b[0]])||b[4]-a[4]));
  for(const q of ord){const k=q[0];
    if(k==='c'&&z<6.8||k==='t'&&z<9||k==='v'&&z<11.2||k==='s'&&(z<12.4||z>15.5))continue;
    const px=ox+mx(q[3])*s,py=oy+my(q[2])*s;if(px<20||px>st.w-20||py<70||py>st.h-20)continue;
    const fs=k==='c'?15:k==='t'?13:12;cx.font=(k==='c'?'800 ':'600 ')+fs+'px Heebo,system-ui,sans-serif';
    const w=cx.measureText(q[1]).width+8;let hit=false;
    for(const u of used){if(Math.abs(u[0]-px)<(u[2]+w)/2&&Math.abs(u[1]-py)<fs+2){hit=true;break}}
    if(hit)continue;used.push([px,py,w]);
    cx.lineWidth=3.5;cx.strokeStyle=halo;cx.strokeText(q[1],px,py);cx.fillStyle=COL.ink;cx.fillText(q[1],px,py)}}
function drawLabels(ox,oy,s){
  const used=new Set();let n=0;
  cx.font='600 11px Heebo,system-ui,sans-serif';cx.textAlign='center';cx.textBaseline='middle';cx.lineJoin='round';
  const halo=getComputedStyle(document.documentElement).getPropertyValue('--card').trim()||'#fff';
  for(const gn of['main','local']){const g=G[gn];if(!g)continue;if(gn==='local'&&!st.lay.local)continue;
    for(let i=0;i<g.n&&n<140;i++){
      const nm=g.name[i];if(!nm||st.z<MINZ[g.cls[i]])continue;
      const b=g.bb;const x0=ox+b[i*4]*s,x1=ox+b[i*4+2]*s,y0=oy+b[i*4+1]*s,y1=oy+b[i*4+3]*s;
      if(x1<0||x0>st.w||y1<0||y0>st.h)continue;
      if(Math.hypot(x1-x0,y1-y0)<nm.length*6.5+10)continue;
      const a=g.off[i],e=g.off[i+1],k=a+((e-a-1)>>1);
      const ax=ox+g.xy[k*2]*s,ay=oy+g.xy[k*2+1]*s,bx=ox+g.xy[k*2+2]*s,by=oy+g.xy[k*2+3]*s;
      const mxp=(ax+bx)/2,myp=(ay+by)/2;
      if(mxp<20||mxp>st.w-20||myp<70||myp>st.h-20)continue;
      const key=Math.round(mxp/80)+','+Math.round(myp/30);if(used.has(key))continue;used.add(key);
      let ang=Math.atan2(by-ay,bx-ax);if(ang>Math.PI/2||ang<-Math.PI/2)ang+=Math.PI;
      cx.save();cx.translate(mxp,myp);cx.rotate(ang);cx.lineWidth=3;cx.strokeStyle=halo;cx.strokeText(nm,0,0);cx.fillStyle=COL.ink;cx.fillText(nm,0,0);cx.restore();n++}}
}
function frame(){if(need&&COL.land)draw();requestAnimationFrame(frame)}
/* ---------- speed cameras ---------- */
const CCOL={orange:'#F28A30',gray:'#8A8FA3',blue:'#2E6BD8',yellow:'#F2C230',white:'#FFFFFF'};
const CNAME={orange:'כתומה',gray:'אפורה',blue:'כחולה',yellow:'צהובה',white:'לבנה'};
function drawCams(ox,oy,s,nv){
  if(!CAM.length||st.z<8.5&&!nv)return;const r=st.z<11?4:st.z<13?8:13;
  for(const c of CAM){const X=ox+mx(c[1])*s,Y=oy+my(c[0])*s,m=nv?Math.max(st.w,st.h):20;if(X<-m||Y<-m||X>st.w+m||Y>st.h+m)continue;
    cx.save();cx.translate(X,Y);if(nv)cx.rotate(nv.phi);cx.fillStyle=CCOL[c[4]]||CCOL.orange;cx.strokeStyle='#1C1B33';cx.lineWidth=r>5?2:1;
    cx.beginPath();cx.arc(0,0,r,0,7);cx.fill();cx.stroke();
    if(r>5){const k=r/13;cx.fillStyle='#1C1B33';const bg=CCOL[c[4]]||CCOL.orange,dot=(x,y,q,f)=>{cx.fillStyle=f;cx.beginPath();cx.arc(x*k,y*k,q*k,0,7);cx.fill()};
      if(c[2]==='red'){cx.fillRect(-4*k,-8.5*k,8*k,17*k);dot(0,-5,2.1,'#E5384F');dot(0,0,2.1,'#F2C230');dot(0,5,2.1,'#18C79A')}
      else if(c[2]==='bus'||c[2]==='rail'){cx.fillRect(-6*k,-7*k,12*k,12*k);cx.fillStyle=bg;cx.fillRect(-4*k,-5*k,8*k,5*k);dot(-3,6,1.8,'#1C1B33');dot(3,6,1.8,'#1C1B33');if(c[2]==='rail'){cx.strokeStyle='#1C1B33';cx.lineWidth=1.5;cx.beginPath();cx.moveTo(-7*k,9*k);cx.lineTo(7*k,9*k);cx.stroke()}}
      else{cx.fillRect(-7*k,-4.5*k,14*k,10*k);cx.fillRect(-3*k,-7*k,6*k,3*k);dot(0,.5,3,bg)}}
    cx.restore()}}
const camText=c=>({red:'מצלמת רמזור',bus:'מצלמת נתיב תחבורה ציבורית',rail:'מצלמה במפגש רכבת'}[c[2]]||'מצלמת מהירות');

/* ---------- interaction ---------- */
const ptrs=new Map();let lastPinch=0,moved=0,downAt=null;
cv.addEventListener('pointerdown',e=>{cv.setPointerCapture(e.pointerId);ptrs.set(e.pointerId,[e.clientX,e.clientY]);moved=0;downAt=[e.clientX,e.clientY];lastPinch=0});
cv.addEventListener('pointermove',e=>{
  if(!ptrs.has(e.pointerId))return;const p=ptrs.get(e.pointerId);
  if(ptrs.size===1){const dx=e.clientX-p[0],dy=e.clientY-p[1];moved+=Math.abs(dx)+Math.abs(dy);const s=scale();st.x-=dx/s;st.y-=dy/s;clampView();dirty()}
  ptrs.set(e.pointerId,[e.clientX,e.clientY]);
  if(ptrs.size===2){const [a,b]=[...ptrs.values()];const d=Math.hypot(a[0]-b[0],a[1]-b[1]);
    if(lastPinch){zoomAt((a[0]+b[0])/2,(a[1]+b[1])/2,Math.log2(d/lastPinch))}lastPinch=d;moved+=10}
});
const up=e=>{const was=ptrs.has(e.pointerId);ptrs.delete(e.pointerId);lastPinch=0;
  if(was&&ptrs.size===0&&moved<8&&e.type==='pointerup')tap(e.clientX,e.clientY)};
cv.addEventListener('pointerup',up);cv.addEventListener('pointercancel',up);
cv.addEventListener('wheel',e=>{e.preventDefault();zoomAt(e.clientX,e.clientY,-e.deltaY*.0015)},{passive:false});
const BX=[mx(34.15),mx(35.95)],BY=[my(33.45),my(29.4)];
function clampView(){st.x=Math.max(BX[0],Math.min(BX[1],st.x));st.y=Math.max(BY[0],Math.min(BY[1],st.y))}
function zoomAt(px,py,dz){
  const r=cv.getBoundingClientRect(),X=px-r.left,Y=py-r.top;const s0=scale();
  const wx=st.x+(X-st.w/2)/s0,wy=st.y+(Y-st.h/2)/s0;
  st.z=Math.max(7.2,Math.min(17,st.z+dz));const s1=scale();
  st.x=wx-(X-st.w/2)/s1;st.y=wy-(Y-st.h/2)/s1;clampView();dirty()}
$('zi').onclick=()=>{const r=cv.getBoundingClientRect();zoomAt(r.left+st.w/2,r.top+st.h/2,1)};
$('zo').onclick=()=>{const r=cv.getBoundingClientRect();zoomAt(r.left+st.w/2,r.top+st.h/2,-1)};

const HW={m:'כביש מהיר',M:'חיבור למהיר',t:'כביש ראשי',T:'חיבור',p:'כביש ראשי',P:'חיבור',s:'כביש אזורי',S:'חיבור',e:'כביש',E:'חיבור',u:'רחוב',r:'רחוב',l:'רחוב משולב',o:'דרך',d:'מדרחוב',k:'דרך עפר',h:'שביל',c:'שביל אופניים',f:'שביל הולכים',b:'נתיב אוטובוסים',z:'מסלול מרוצים'};
function nearest(wx,wy,rad){
  let best=null,bd=rad*rad;
  for(const gn of ['main','tracks','local']){const g=G[gn];if(!g)continue;
    if((gn==='tracks'&&!st.lay.trails)||(gn==='local'&&!st.lay.local))continue;
    for(let i=0;i<g.n;i++){
      if(st.z<MINZ[g.cls[i]])continue;
      const b=g.bb;if(wx<b[i*4]-rad||wx>b[i*4+2]+rad||wy<b[i*4+1]-rad||wy>b[i*4+3]+rad)continue;
      for(let j=g.off[i];j<g.off[i+1]-1;j++){
        const ax=g.xy[j*2],ay=g.xy[j*2+1],bx=g.xy[j*2+2],by=g.xy[j*2+3];
        const dx=bx-ax,dy=by-ay,L=dx*dx+dy*dy;let t=L?((wx-ax)*dx+(wy-ay)*dy)/L:0;t=Math.max(0,Math.min(1,t));
        const d=(ax+t*dx-wx)**2+(ay+t*dy-wy)**2;if(d<bd){bd=d;best=[g,i]}}}}
  return best}
function tap(X,Y){
  const r=cv.getBoundingClientRect();const s=scale();
  const wx=st.x+(X-r.left-st.w/2)/s,wy=st.y+(Y-r.top-st.h/2)/s;
  st.pin={x:wx,y:wy};const hit=nearest(wx,wy,16/s);
  showPin(ilat(wy),ilon(wx),hit);dirty()}

const esc=t=>String(t).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
function legalText(g,i){
  const L=legal(g,i,st.veh),v=VNAME[st.veh];
  if(g.flag[i])return'אסור או מוגבל לפי המפה (פרטי / צבאי / באישור)';
  if(L===1)return'נראה אסור ל'+v+' לפי הנתונים';
  if(L===2)return'מתאים ל'+v+' לפי הנתונים';
  if(L===3)return'דרך שטח, לא מומלץ לרכב רגיל';
  return'אין הגבלה ידועה ל'+v}
const fmtD=m=>m>=1000?(m/1000).toFixed(m>=10000?0:1)+' ק״מ':(m>=100?Math.round(m/10)*10:Math.round(m))+' מ׳';
const fmtMin=m=>m>=60?Math.floor(m/60)+' שע׳'+(m%60?' '+(m%60)+' דק׳':''):m+' דק׳';
const clock=sec=>{const d=new Date(Date.now()+sec*1000);return String(d.getHours()).padStart(2,'0')+':'+String(d.getMinutes()).padStart(2,'0')};
function card(html){st.lay.shel=false;const el=$('pin');el.innerHTML='<div>'+html+'</div>';el.hidden=false;const x=el.querySelector('.x');if(x)x.onclick=closeCard;return el}
function closeCard(){st.lay.shel=false;$('pin').hidden=true;st.pin=null;st.route=null;rq++;dirty()}
let rq=0;
function showPin(lat,lon,hit,title){
  st.route=null;rq++;
  let name=title||'נקודה על המפה',extra='';
  const c=CAM.find(c=>meters(mx(c[1]),my(c[0]),mx(lon),my(lat))<18e6/scale()/.4);
  if(hit){const[g,i]=hit,nm=g.name[i]||'',rf=g.ref[i]&&!nm.includes(g.ref[i])?' · כביש '+g.ref[i]:'';
    if(!title)name=(nm||HW[g.cls[i]])+rf;
    extra=esc(HW[g.cls[i]]+(g.ms[i]?' · מותר עד '+g.ms[i]+' קמ״ש':'')+(g.ow[i]?' · חד־סטרי':''))+'<br>'+esc(legalText(g,i))}
  if(c&&!title){name=camText(c);extra=(c[6]?esc(c[6])+'<br>':'')+'צבע: '+(CNAME[c[4]]||'לא ידוע')+(c[5]!=null?' · מצלמת נסיעה '+{0:'צפונה',90:'מזרחה',180:'דרומה',270:'מערבה'}[c[5]]:'')+'<br>לפי רשימה רשמית מ־'+esc(camInfo&&camInfo.date||'')+'. חלק מהעמדות ריקות, ומצלמות ניידות או חדשות לא מופיעות.'}
  const el=card('<b>'+esc(name)+'</b>'+(extra?'<div class="sub">'+extra+'</div>':'')+'<div class="acts"><button class="go" id="pgo">נווטו לכאן</button><button class="go alt" id="psh">שיתוף הנקודה</button><button class="go x">סגירה</button></div>');
  $('pgo').onclick=()=>plan(lat,lon,name==='נקודה על המפה'?'הנקודה שבחרתם':name);
  $('psh').onclick=()=>shareCard(lat,lon,name)}

/* ---------- search: places first, then streets with their town ---------- */
let SI=null;
function buildIndex(){
  const T=PL.filter(p=>p[0]!=='s').map(p=>[p[2],p[3],p[1],{c:5,t:2.2,v:.6}[p[0]]]),grid=new Map();
  for(const t of T){const k=Math.floor(t[0]*10)+'_'+Math.floor(t[1]*10);(grid.get(k)||grid.set(k,[]).get(k)).push(t)}
  const town=(la,lo)=>{let b='',bd=12;const a=Math.floor(la*10),c=Math.floor(lo*10);for(let i=-1;i<2;i++)for(let j=-1;j<2;j++)for(const t of grid.get((a+i)+'_'+(c+j))||[]){const d=Math.hypot((t[0]-la)*111,(t[1]-lo)*94)-t[3];if(d<bd){bd=d;b=t[2]}}return b};
  SI=[];for(const p of PL)SI.push({n:p[1],c:'',la:p[2],lo:p[3],k:{c:'עיר',t:'עיר / יישוב',v:'יישוב',s:'שכונה'}[p[0]],r:{c:0,t:1,v:2,s:3}[p[0]]});
  for(const gn of['main','local']){const g=G[gn];if(!g)continue;const seen=new Map();
    for(let i=0;i<g.n;i++){const nm=g.name[i]||(g.ref[i]?'כביש '+g.ref[i]:'');if(!nm)continue;
      const m=(g.off[i]+g.off[i+1]-1)>>1,x=g.xy[m*2],y=g.xy[m*2+1],la=ilat(y),lo=ilon(x);
      const cell=nm+'|'+Math.floor(la*25)+'|'+Math.floor(lo*25);if(seen.has(cell))continue;const c=T.length?town(la,lo):'';const key=nm+'|'+c;seen.set(cell,1);if(seen.has(key))continue;seen.set(key,1);
      SI.push({n:nm,c,la,lo,k:HW[g.cls[i]],r:4,g,i})}}}
const nq=s=>s.replace(/["'׳״`\-־]/g,'').replace(/\s+/g,' ').trim();
function find(q){
  if(!SI)buildIndex();
  const m=q.match(/^\s*(\d{2}\.\d+)\s*[, ]\s*(\d{2}\.\d+)\s*$/);if(m&&inIsrael(+m[1],+m[2]))return[{n:'נקודה '+m[1]+', '+m[2],c:'',la:+m[1],lo:+m[2],k:'קואורדינטות',r:0}];
  q=nq(q).replace(/^(רחוב|רח) /,'');const tk=q.split(' ').filter(t=>!/^\d+$/.test(t)||/^(כביש )?\d+$/.test(q)),la=st.me?st.me.lat:ilat(st.y),lo=st.me?st.me.lon:ilon(st.x),out=[];
  if(!tk.length)return[];const num=/^\d+$/.test(q);
  for(const e of SI){if(!e.q)e.q=nq(e.n);if(!e.h)e.h=' '+e.q+' '+nq(e.c);let ok=true;
    if(num)ok=e.q==='כביש '+q||(e.g&&e.g.ref[e.i]===q);else for(const t of tk)if(!e.h.includes(' '+t)){ok=false;break}
    if(!ok)continue;const d=Math.hypot((e.la-la)*111,(e.lo-lo)*94);
    let s=d*.35+(e.r<4?e.r*4:14);if(e.q===q)s-=60;else if(e.q.startsWith(q))s-=25;else if(!e.q.includes(tk[0]))s+=40;out.push([s,e,d])}
  out.sort((a,b)=>a[0]-b[0]);return out.slice(0,8).map(o=>Object.assign({d:o[2]},o[1]))}
let qt=0;
$('q').addEventListener('input',()=>{clearTimeout(qt);qt=setTimeout(()=>{
  const q=$('q').value.trim(),box=$('res');if(q.length<2&&!/^\d$/.test(q)){box.hidden=true;return}
  const out=find(q);box.innerHTML='';
  if(!out.length){box.innerHTML='<button disabled>לא נמצא. נסו שם רחוב ועיר, בלי מספר בית</button>';box.hidden=false;return}
  for(const e of out){const b=document.createElement('button');b.innerHTML='<span></span><small></small>';
    b.firstChild.textContent=e.n+(e.c?', '+e.c:'');b.lastChild.textContent=e.k+(e.d!=null?' · '+fmtD(Math.round(e.d*1000)):'');
    b.onclick=()=>{st.x=mx(e.lo);st.y=my(e.la);st.z=Math.max(st.z,e.r<2?12.5:14.5);st.pin={x:st.x,y:st.y};showPin(e.la,e.lo,e.g?[e.g,e.i]:null,e.n+(e.c?', '+e.c:''));box.hidden=true;$('q').blur();dirty()};
    box.appendChild(b)}
  box.hidden=false},160)});

/* ---------- vehicle chooser + layers ---------- */
function vehBtn(){$('vbtn').innerHTML=VICO[st.veh]+'<span><small>אני על</small>'+esc(VNAME[st.veh])+'</span>'}
function choose(first){
  $('vtitle').textContent=first?'על מה נוסעים?':'אני על…';
  $('vtext').textContent=first?'בוחרים פעם אחת, והמסלולים יתאימו לכלי. אפשר להחליף בכל רגע מהכפתור הסגול במפה.':'המסלול יתאים לכלי שתבחרו.';
  const g=$('vgrid');g.innerHTML='';
  VEH.forEach(([k,t])=>{const b=document.createElement('button');b.className='vcard';b.innerHTML=VICO[k]+'<span>'+esc(t)+'</span>';b.setAttribute('aria-pressed',!first&&st.veh===k);
    b.onclick=()=>{const ch=st.veh!==k;st.veh=k;ls.set('veh',k);$('choose').hidden=true;vehBtn();chips();dirty();if(first)askLoc();
      if(ch&&dest&&st.route)plan(dest.lat,dest.lon,dest.name);else if(st.pin&&!st.route&&!$('pin').hidden&&$('pgo')&&ch)showPin(ilat(st.pin.y),ilon(st.pin.x),nearest(st.pin.x,st.pin.y,16/scale()))};
    g.appendChild(b)});
  $('choose').hidden=false}
$('vbtn').onclick=()=>choose(false);
function chips(){
  const l=$('lay');l.innerHTML='';
  LAY.forEach(([k,t])=>{const b=document.createElement('button');b.className='chip';b.textContent=t;b.setAttribute('aria-pressed',st.lay[k]);
    b.onclick=()=>{st.lay[k]=!st.lay[k];chips();dirty()};l.appendChild(b)});
  $('leg').innerHTML=(st.lay.legal?'<span><i style="background:var(--no)"></i>אסור או לא מתאים ל'+VNAME[st.veh]+'</span><span><i style="background:var(--mint)"></i>'+(st.veh==='bike'?'רחוב שקט / שביל':'דרך שטח מתאימה')+'</span>':'')+(st.lay.trails?'<span><i style="background:var(--trail)"></i>דרך עפר</span>':'');
  requestAnimationFrame(resize)}
$('blay').onclick=()=>{$('layers').hidden=!$('layers').hidden;requestAnimationFrame(resize)};
let tt=0;function toast(t,ms){const e=$('toast');e.textContent=t;e.hidden=false;clearTimeout(tt);tt=setTimeout(()=>{e.hidden=true},ms||4000)}

/* ---------- GPS ---------- */
let GW=null,firstFix=[];
function startGPS(){
  if(!navigator.geolocation)return Promise.reject(Error('nogps'));
  const p=new Promise((a,b)=>firstFix.push([a,b]));
  if(st.me&&Date.now()-st.me.t<15000){firstFix.pop();if(GW===null)watch();return Promise.resolve(st.me)}
  // a phone that stands still may not send new fixes: ask once more, and fall back to the last known point
  if(GW===null)watch();else navigator.geolocation.getCurrentPosition(onPos,e=>{const f=firstFix;firstFix=[];for(const x of f)st.me&&Date.now()-st.me.t<6e5?x[0](st.me):x[1](e)},{enableHighAccuracy:true,maximumAge:60000,timeout:6000});
  return p}
function stopGPS(){if(GW!==null){navigator.geolocation.clearWatch(GW);GW=null}}
let centred=false;
function onPos(p){const c=p.coords,la=c.latitude,lo=c.longitude,now=Date.now(),old=st.me;
    let ax=mx(lo),ay=my(la),sp=c.speed!=null&&c.speed>=0?c.speed:null,hd=c.heading!=null&&!isNaN(c.heading)&&c.heading>=0&&(sp||0)>1.5?c.heading*Math.PI/180:null;
    if(old&&(sp==null||hd==null)){const d=meters(old.x,old.y,mx(lo),my(la)),dt=(now-old.t)/1000;
      if(sp==null&&dt>.3)sp=Math.min(60,d/dt);if(hd==null){const a=meters(old.ax,old.ay,mx(lo),my(la));if(a>12)hd=Math.atan2(mx(lo)-old.ax,-(my(la)-old.ay));else{ax=old.ax;ay=old.ay;if((sp||0)>=1.5)hd=old.hd}}}
    st.me={ax,ay,lat:la,lon:lo,x:mx(lo),y:my(la),acc:c.accuracy||30,sp:sp||0,hd:hd!=null?hd:(old&&(sp||0)<1.5?old.hd:null),t:now};ls.set('gps',1);
    $('loc').style.color='#2E6BD8';for(const f of firstFix)f[0](st.me);firstFix=[];
    if(!inIsrael(la,lo)){if(!centred){centred=true;toast('המיקום שלך מחוץ לאזור המפה (ישראל בלבד)')}return}
    if(!centred&&!st.nav&&!st.pin&&!st.route){centred=true;st.x=st.me.x;st.y=st.me.y;st.z=Math.max(st.z,15)}
    if(st.nav&&st.nav.live)navFix();dirty()}
function watch(){
  GW=navigator.geolocation.watchPosition(onPos,
   e=>{const f=firstFix;firstFix=[];for(const x of f)x[1](e);if(e.code===1){stopGPS();ls.set('gps',null)}},
   {enableHighAccuracy:true,maximumAge:1000,timeout:20000})}
const gpsMsg=e=>e&&e.code===1?'האייפון לא נותן לאפליקציה את המיקום.':'עוד אין קליטת GPS. כדאי לצאת לשטח פתוח ולנסות שוב.';
const locSteps='<div class="sub">האייפון חוסם את השאלה, ואפשר לפתוח אותה רק בהגדרות. עושים את זה פעם אחת:</div><ol class="steps"><li>פותחים <b>הגדרות</b> באייפון</li><li><b>פרטיות ואבטחה</b>, ואז <b>שירותי מיקום</b></li><li>מוודאים שהמתג למעלה <b>דולק</b></li><li>לוחצים על <b>אתרי Safari</b> ובוחרים <b>בעת השימוש באפליקציה</b></li><li>חוזרים לכאן ולוחצים <b>לנסות שוב</b></li></ol>';
/* The question comes from us first; the tap on "yes" opens the iPhone's own question. */
function gotLoc(){if(st.pin||st.route||st.nav)return;closeCard();toast('המיקום פועל')}
function askLoc(){if(st.nav)return;card('<b>לשתף את המיקום שלך עם האפליקציה?</b><div class="sub">כך האפליקציה תראה איפה אתם, תנווט ותתריע לפני מצלמות. המיקום נשאר בטלפון ולא נשלח לאף אחד.</div><div class="sub">אחרי ״כן״ האייפון ישאל שוב. לוחצים שם <b>אישור</b>.</div><div class="acts"><button class="go" id="ly">כן, לשתף</button><button class="go x">לא עכשיו</button></div>');
  $('ly').onclick=()=>{const b=$('ly');b.disabled=true;b.textContent='מחכים לאישור…';locate().then(gotLoc).catch(locFail)}}
function locate(){centred=true;return startGPS().then(m=>{if(inIsrael(m.lat,m.lon)){st.x=m.x;st.y=m.y;st.z=Math.max(st.z,15);dirty()}return m})}
let blocked=false;
function locFail(e){if(!e||e.code!==1){if($('ly'))closeCard();toast(gpsMsg(e),8000);return}
  blocked=true;card('<b>המיקום עדיין חסום</b>'+locSteps+'<div class="acts"><button class="go" id="lr">לנסות שוב</button><button class="go x">סגירה</button></div>');$('lr').onclick=retryLoc}
/* Safari remembers a "no" until the page reloads, so a second try reloads and asks right away */
function retryLoc(){ls.set('gps',1);location.reload()}
document.addEventListener('visibilitychange',()=>{if(document.visibilityState==='visible'&&blocked&&!st.nav)startGPS().then(()=>{blocked=false;gotLoc()}).catch(()=>{})});
$('loc').onclick=()=>locate().catch(locFail);

/* ---------- sharing a point ---------- */
function shareCard(lat,lon,name){
  const p=lat.toFixed(5)+','+lon.toFixed(5),mine=!name,here=location.protocol==='https:'?location.origin+location.pathname.replace(/index\.html$/,'')+'?p='+p:null;
  const text=(mine?'אני כאן עכשיו 📍':'נקודה: '+name+' 📍')+'\nhttps://maps.google.com/?q='+p+(here?'\nבאפליקציה שלי: '+here:'');
  card('<b>'+(mine?'שיתוף המיקום שלי':'שיתוף הנקודה')+'</b><div class="sub">נשלח קישור לנקודה הזאת בלבד. הוא לא זז איתך.</div><div class="acts"><a class="go" id="wa" target="_blank" rel="noopener">שליחה בוואטסאפ</a>'+(navigator.share?'<button class="go alt" id="osh">אפליקציה אחרת</button>':'')+'<button class="go x">סגירה</button></div>');
  $('wa').href='https://wa.me/?text='+encodeURIComponent(text);if($('osh'))$('osh').onclick=()=>navigator.share({text}).catch(()=>{})}
$('bshare').onclick=()=>{toast('מחפש את המיקום שלך…');startGPS().then(m=>{$('toast').hidden=true;shareCard(m.lat,m.lon,null)}).catch(e=>{$('toast').hidden=true;locFail(e)})};

/* ---------- voice ---------- */
let VO=null;const SY=window.speechSynthesis;
function pickVoice(){if(!SY)return;const v=SY.getVoices();VO=v.find(x=>/^he|^iw/i.test(x.lang))||null}
if(SY){pickVoice();SY.addEventListener&&SY.addEventListener('voiceschanged',pickVoice)}
const say=(t,force,after)=>{window.__said&&window.__said.push(t);if(!SY||(st.mute&&!force))return;try{if(!after)SY.cancel();SY.resume();const u=new SpeechSynthesisUtterance(t);u.lang='he-IL';if(VO)u.voice=VO;u.rate=1;SY.speak(u)}catch(e){}};
/* iPhone allows sound only after a touch, so the first touch opens it */
let AC=null;const openSound=()=>{try{if(!AC){const A=window.AudioContext||window.webkitAudioContext;if(A)AC=new A();if(SY&&!SY.speaking){const u=new SpeechSynthesisUtterance(' ');u.volume=0;SY.speak(u)}}if(AC&&AC.state!=='running')AC.resume().catch(()=>{})}catch(e){}};
addEventListener('pointerup',openSound,true);
function chime(strong){window.__chimes=(window.__chimes||0)+1;if(st.mute||!AC)return;try{if(AC.state!=='running')AC.resume().catch(()=>{});
  (strong?[1175,1175,1175]:[880,1175]).forEach((f,i)=>{const t=AC.currentTime+.03+i*.19,o=AC.createOscillator(),g=AC.createGain();o.frequency.value=f;g.gain.setValueAtTime(.0001,t);g.gain.exponentialRampToValueAtTime(.45,t+.02);g.gain.exponentialRampToValueAtTime(.0001,t+.17);o.connect(g).connect(AC.destination);o.start(t);o.stop(t+.18)})}catch(e){}}

/* ---------- camera alert: a sound, a short voice line and a countdown, about 14 seconds before the camera ---------- */
const camSaid=new Map(),camDist=v=>Math.max(220,Math.min(500,v*14));
const camLine=(c,d,l)=>camText(c)+(CNAME[c[4]]?' '+CNAME[c[4]]:'')+' בעוד '+fmtD(d)+(l?' · מותר '+l:'');
function camAlert(el,c,d,l,v){ // c: camera or null, d: metres left, l: speed limit or 0, v: metres per second
  el.hidden=!c;if(!c){el.c=null;return}
  const over=!!l&&v*3.6>l+3;
  if(el.c!==c){el.c=c;el.d0=Math.max(d,60);el.innerHTML='<span class="ci"><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linejoin="round"><path d="M3 8h4l2-3h6l2 3h4v11H3z"/><circle cx="12" cy="13" r="3.600"/></svg></span><span class="ct"><b></b><small></small></span><span class="cl"></span><i class="cb"></i>';el.querySelector('small').textContent=camText(c)+(CNAME[c[4]]?' '+CNAME[c[4]]:'')}
  el.querySelector('b').textContent=d<25?'ממש כאן':'בעוד '+fmtD(d);const L=el.querySelector('.cl');L.hidden=!l;L.textContent=l||'';
  el.querySelector('.cb').style.width=Math.max(0,Math.min(100,100*d/el.d0))+'%';el.classList.toggle('over',over);
  const now=Date.now(),q=camSaid.get(c);
  if(!q||now-q.t>3e5){camSaid.set(c,{t:now,near:false});chime();say(camText(c)+' לפניכם'+(l?', מותר '+l:'')+(over?'. האטו':''),false,true)}
  else if(!q.near&&over&&d<Math.max(80,v*6)){q.near=true;chime(true)}}
/* driving without a route, or off it: the camera must be ahead, on our line and facing our direction */
function camAhead(m){if(!m||m.hd==null||m.sp<4||m.acc>60||Date.now()-m.t>6000)return null;
  const D=camDist(m.sp),sx=Math.sin(m.hd),sy=-Math.cos(m.hd);let b=null;
  for(const c of CAM){const X=mx(c[1]),Y=my(c[0]),d=meters(m.x,m.y,X,Y);if(d>D)continue;const k=d/(Math.hypot(X-m.x,Y-m.y)||1),f=((X-m.x)*sx+(Y-m.y)*sy)*k,o=Math.abs((X-m.x)*sy-(Y-m.y)*sx)*k;
    if(f<-10||o>Math.max(35,f*.12)||c[5]!=null&&Math.cos(m.hd-c[5]*Math.PI/180)<.5)continue;if(!b||f<b.d)b={c,d:Math.max(0,f)}}
  return b}
function freeCam(){const m=st.me,on=!st.nav&&m&&m.sp>=4&&Date.now()-m.t<6000,a=on?camAhead(m):null;camAlert($('cam2'),a&&a.c,a?a.d:0,a&&a.c[2]==='speed'?a.c[3]:0,on?m.sp:0);
  if(!st.nav){if(on){freeT=Date.now();wake(true)}else if(WL&&Date.now()-freeT>12e4)wake(false)}}
let freeT=0;setInterval(freeCam,1000);
const sayD=m=>m>=1500?'בעוד '+(Math.round(m/500)/2)+' קילומטר':m>=850?'בעוד קילומטר':'בעוד '+Math.max(50,Math.round(m/50)*50)+' מטר';
const ORD=['','הראשונה','השנייה','השלישית','הרביעית','החמישית','השישית','השביעית'];
function turnText(t){const R=t.a>0,to=t.n?(/^\d+$/.test(t.n)?' אל כביש '+t.n:' אל '+t.n):'';
  return t.t==='rb'?'בכיכר, צאו ביציאה '+(ORD[t.x]||'ה־'+t.x)+to:t.t==='uturn'?'בצעו פניית פרסה':t.t==='exit'?'צאו מהכביש '+(R?'ימינה':'שמאלה')+to:
    t.t==='keep'?'היצמדו '+(R?'לימין':'לשמאל')+to:t.t==='slight'?'פנו קלות '+(R?'ימינה':'שמאלה')+to:'פנו '+(R?'ימינה':'שמאלה')+to}
function muteBtn(){$('mute').innerHTML=ic(st.mute?'<path d="M8 19v10h7l10 8V11l-10 8zM33 19l9 10M42 19l-9 10"/>':'<path d="M8 19v10h7l10 8V11l-10 8zM32 18c3 3 3 9 0 12M37 13c6 6 6 16 0 22"/>');$('mute').setAttribute('aria-label',st.mute?'להפעיל קול':'להשתיק')}
$('mute').onclick=()=>{st.mute=!st.mute;ls.set('mute',st.mute);if(st.mute&&SY)SY.cancel();else say('הקול פועל');muteBtn()};

/* ---------- planning a route ---------- */
let dest=null;
function toR(r){const n=r.lat.length,px=new Float64Array(n),py=new Float64Array(n);for(let i=0;i<n;i++){px[i]=mx(r.lon[i]);py[i]=my(r.lat[i])}r.px=px;r.py=py;r.idx=0;
  r.cams=[];if(CAM.length&&r.lim){let x0=1,x1=0,y0=1,y1=0;for(let i=0;i<n;i++){x0=Math.min(x0,px[i]);x1=Math.max(x1,px[i]);y0=Math.min(y0,py[i]);y1=Math.max(y1,py[i])}
    for(const c of CAM){const X=mx(c[1]),Y=my(c[0]);if(X<x0-1e-6||X>x1+1e-6||Y<y0-1e-6||Y>y1+1e-6)continue;const p=project(r,X,Y,0,n-1);if(p.off>45)continue;if(c[5]!=null){const h=Math.atan2(px[p.i+1]-px[p.i],-(py[p.i+1]-py[p.i]))-c[5]*Math.PI/180;if(Math.cos(h)<.3)continue}r.cams.push({s:p.s,c})}r.cams.sort((a,b)=>a.s-b.s)}
  return r}
function project(R,X,Y,i0,i1){let bd=1e9,bi=i0,bf=0;for(let i=i0;i<i1;i++){const ax=R.px[i],ay=R.py[i],bx=R.px[i+1]-ax,by=R.py[i+1]-ay,l2=bx*bx+by*by||1e-22;
    let f=((X-ax)*bx+(Y-ay)*by)/l2;f=f<0?0:f>1?1:f;const d=(ax+bx*f-X)**2+(ay+by*f-Y)**2;if(d<bd){bd=d;bi=i;bf=f}}
  return{off:Math.sqrt(bd)*40075016*Math.cos(ilat(Y)*Math.PI/180),i:bi,f:bf,s:R.cum[bi]+(R.cum[bi+1]-R.cum[bi])*bf}}
const list=a=>a.length<2?a.join(''):a.slice(0,-1).join(', ')+' ו'+a[a.length-1];
function whyHTML(R,av){
  const v=VNAME[st.veh],out=[],A=[...(av?av.roads:[])];
  const f=A.filter(o=>o.why==='forbid').map(o=>o.n),u=A.filter(o=>o.why==='unfit').map(o=>o.n),q=A.filter(o=>o.why==='fast').map(o=>o.n);
  if(f.length)out.push('<div class="why">עוקפים את <b>'+esc(list(f))+'</b>: אסור ל'+v+'.</div>');
  if(u.length)out.push('<div class="why">עוקפים את <b>'+esc(list(u))+'</b>: לא מתאים ל'+v+'.</div>');
  if(q.length)out.push('<div class="why">'+(R.fast>1500?'משתדלים לעקוף':'עוקפים')+' את <b>'+esc(list(q))+'</b>: כביש מהיר מדי ל'+v+'.</div>');
  if((st.veh==='scoot'||st.veh==='bike')&&R.fast>800)out.push('<div class="why warn">שימו לב: '+fmtD(R.fast)+' מהמסלול הם על כביש בין־עירוני מהיר. '+(R.around?'הדרך שעוקפת אותו ארוכה בהרבה ('+fmtD(R.around)+').':'לא מצאנו דרך שעוקפת אותו.')+'</div>');
  if((st.veh==='rzr'||st.veh==='atv')&&R.road>300)out.push('<div class="why warn">'+fmtD(R.road)+' מהמסלול הם על כביש רגיל. בדקו שמותר לכלי שלכם לנסוע שם.</div>');
  if(R.snap1>80)out.push('<div class="why">המסלול מגיע לדרך הקרובה, '+fmtD(R.snap1)+' מהנקודה.</div>');
  return out.join('')}
function fit(R){let x0=1,x1=0,y0=1,y1=0;for(let i=0;i<R.px.length;i++){x0=Math.min(x0,R.px[i]);x1=Math.max(x1,R.px[i]);y0=Math.min(y0,R.py[i]);y1=Math.max(y1,R.py[i])}
  const top=document.querySelector('.top').getBoundingClientRect().bottom+22,bot=$('pin').firstChild.getBoundingClientRect().top-22,h=Math.max(90,bot-top);
  st.z=Math.max(6.5,Math.min(16,Math.log2(Math.min((st.w-50)/(Math.max(x1-x0,1e-7)*256),h/(Math.max(y1-y0,1e-7)*256)))));
  st.x=(x0+x1)/2;st.y=(y0+y1)/2+(st.h/2-(top+h/2))/scale();dirty()}
async function plan(lat,lon,name){
  const id=++rq;dest={lat,lon,name};st.pin={x:mx(lon),y:my(lat)};
  const busy=t=>{card('<b>'+esc(name)+'</b><div class="sub">'+t+'</div><div class="acts"><button class="go x">ביטול</button></div>')};
  busy('מחפשים את המיקום שלך…');
  let me=null,err=null;try{me=await Promise.race([startGPS(),new Promise((_,b)=>setTimeout(()=>b({code:3}),9000))])}catch(e){err=e}
  if(id!==rq)return;if(me&&!inIsrael(me.lat,me.lon))me=null;
  const A=me?[me.lat,me.lon]:[ilat(st.y),ilon(st.x)];
  if(!me&&st.pin&&meters(st.x,st.y,st.pin.x,st.pin.y)<150){card('<b>'+esc(name)+'</b><div class="why warn">'+esc(gpsMsg(err))+'</div>'+(err&&err.code===1?locSteps:'')+'<div class="acts"><button class="go" id="again">לנסות שוב</button><button class="go x">סגירה</button></div>');$('again').onclick=()=>{if(!err||err.code!==1)return plan(lat,lon,name);ls.set('gps',1);location.href=location.pathname+'?p='+lat.toFixed(5)+','+lon.toFixed(5)};return}
  busy('מחשבים מסלול ל'+VNAME[st.veh]+'… בפעם הראשונה זה לוקח קצת יותר.');
  let R=null;try{R=await call('route',st.veh,A,[lat,lon],me?me.hd:null)}catch(e){if(id===rq)card('<b>לא הצלחנו לטעון את מנוע המסלולים</b><div class="sub">בדקו שיש אינטרנט ונסו שוב.</div><div class="acts"><button class="go x">סגירה</button></div>');return}
  if(id!==rq)return;
  if(!R){card('<b>'+esc(name)+'</b><div class="why warn">לא נמצאה דרך שמתאימה ל'+VNAME[st.veh]+' ליעד הזה.</div><div class="acts"><button class="go x">סגירה</button></div>');return}
  toR(R);R.destName=name;R.dLat=lat;R.dLon=lon;st.route=R;
  const show=av=>{
    const g=st.veh==='car'||st.veh==='moto'||st.veh==='bike';
    card('<div class="sub">'+esc(name)+' · '+VNAME[st.veh]+'</div><div class="big">'+fmtMin(Math.max(1,Math.round(R.sec/60)))+' · '+fmtD(R.total)+'</div><div class="sub">הגעה בערך ב־'+clock(R.sec)+', בלי לחשב פקקים'+(R.cams.length?' · '+(R.cams.length===1?'מצלמה קבועה אחת':R.cams.length+' מצלמות קבועות')+' בדרך':'')+'</div>'+whyHTML(R,av)+(me?'':'<div class="why warn">אין מיקום חי, אז המסלול מתחיל ממרכז המפה. אפשר רק לראות הדגמה.</div>')+
      '<div class="acts"><button class="go" id="start">'+(me?'התחלת ניווט':'הדגמת המסלול')+'</button>'+(g?'<a class="go alt" id="gm" target="_blank" rel="noopener">גוגל מפות (עובד גם נעול)</a>':'')+'<button class="go x">סגירה</button></div>');
    if($('gm'))$('gm').href='https://www.google.com/maps/dir/?api=1&destination='+lat.toFixed(6)+','+lon.toFixed(6)+'&travelmode='+(st.veh==='bike'?'bicycling':'driving');
    $('start').onclick=()=>enterDrive(R,!!me)};
  show(null);fit(R);
  if(st.veh!=='car'&&st.veh!=='moto'){try{const av=await call('avoided',st.veh,A,[lat,lon],R.seq);if(id===rq&&!st.nav&&av){R.av=av;show(av);fit(R)}}catch(e){}}}

/* ---------- keep the screen on; continue after the phone was locked ---------- */
let WL=null;
async function wake(on){try{if(on){if(!WL&&navigator.wakeLock&&document.visibilityState==='visible'){WL=await navigator.wakeLock.request('screen');WL.addEventListener('release',()=>{WL=null})}}else if(WL){const w=WL;WL=null;await w.release()}}catch(e){WL=null}}
document.addEventListener('visibilitychange',()=>{
  if(document.visibilityState==='hidden'){ls.set('view',[ilat(st.y),ilon(st.x),st.nav?14:st.z]);if(st.nav)st.nav.away=Date.now();return}
  if(st.nav){wake(true);const n=st.nav;if(n.live){stopGPS();watch();if(n.away&&Date.now()-n.away>5000){n.lastRR=0;n.back=true;say('ממשיכים בניווט')}}}
  else if(GW!==null){stopGPS();watch()}dirty()});
addEventListener('pagehide',()=>ls.set('view',[ilat(st.y),ilon(st.x),st.nav?14:st.z]));
function offerResume(){const n=ls.get('nav',null);if(!n||Date.now()-n.t>3*3600e3){ls.set('nav',null);return}
  card('<b>להמשיך בניווט?</b><div class="sub">'+esc(n.name)+' · '+VNAME[n.veh]+'</div><div class="acts"><button class="go" id="rs">להמשיך</button><button class="go x">לא עכשיו</button></div>');
  $('pin').querySelector('.x').onclick=()=>{ls.set('nav',null);closeCard()};
  $('rs').onclick=()=>{st.veh=n.veh;vehBtn();say('ממשיכים');plan(n.lat,n.lon,n.name).then(()=>{if(st.route&&st.me)enterDrive(st.route,true)})}}

/* ---------- live navigation ---------- */
let navTimer=null;
function setNavUI(on){
  $('nav').hidden=!on;$('sheet').hidden=on;document.querySelector('.top').hidden=on;document.querySelector('.zoom').hidden=on;$('pin').hidden=true;
  cv.classList.toggle('tilt',on);document.querySelector('.attr').hidden=on;requestAnimationFrame(resize);dirty()}
function startNav(R,live,o){
  const n=R.px.length-1;R.idx=0;
  st.nav={R,live,tx:R.px[n],ty:R.py[n],phi:Math.atan2(R.px[1]-R.px[0],-(R.py[1]-R.py[0])),t0:performance.now(),dv:o.walk?6:Math.max(14,R.total/90),s:0,sd:0,v:0,tFix:performance.now(),offc:0,lastRR:performance.now(),done:false,...o};
  st.pin=null;st.route=null;st.x=R.px[0];st.y=R.py[0];st.z=o.walk?17:16.3;$('dark').hidden=true;$('cam').hidden=true;
  setNavUI(true);wake(true);if(live&&st.me)navFix();navUpdate();clearInterval(navTimer);navTimer=setInterval(navUpdate,100)}
function enterDrive(R,live){
  st.alarm=false;$('cam2').hidden=true;$('nsv').hidden=true;$('nsub2').textContent='';$('nmode').textContent=VNAME[st.veh];$('ntl').textContent=R.destName;$('nad').textContent=live?'':'הדגמה, לא מיקום אמיתי';
  if(live)ls.set('nav',{lat:R.dLat,lon:R.dLon,name:R.destName,veh:st.veh,t:Date.now()});
  const t=R.turns[0];if(t)t.s1=1;startNav(R,live,{});
  const av=R.av&&R.av.roads.filter(o=>o.why==='forbid').map(o=>o.n);
  say('מתחילים בנסיעה. '+(av&&av.length?'עוקפים את '+list(av)+', אסור ל'+VNAME[st.veh]+'. ':'')+(t?sayD(R.cum[t.i])+' '+turnText(t):''))}
function navFix(){
  const n=st.nav,m=st.me;if(!n||!m||n.done)return;const R=n.R,now=performance.now();
  let i1=R.idx+1;const lim=n.s+Math.max(500,(m.sp+10)*12);while(i1<R.px.length-1&&R.cum[i1]<lim)i1++;
  const thr=n.walk?Math.max(30,m.acc*1.2):Math.max(40,Math.min(90,m.acc*1.3));
  let p=project(R,m.x,m.y,Math.max(0,R.idx-6),i1);
  if(p.off>thr){const q=project(R,m.x,m.y,0,R.px.length-1);if(q.off<p.off&&q.off<thr)p=q}
  n.tFix=now;
  if(p.off<=thr){n.on=true;n.offc=0;n.s=p.s;n.v=m.sp;if(Math.abs(n.sd-n.s)>150||n.back){n.sd=n.s;R.idx=0}n.back=false}
  else{n.on=false;n.v=0;n.offc++;if(m.acc<100&&n.offc>=(n.back?1:3)&&!n.rr&&now-n.lastRR>6000)reroute()}}
async function reroute(){
  const n=st.nav,m=st.me;n.rr=true;$('gps').textContent='מחשבים מסלול מחדש…';$('gps').hidden=false;
  try{const R=await(n.walk?call('walk',m.lat,m.lon,n.shel):call('route',st.veh,[m.lat,m.lon],[n.R.dLat,n.R.dLon],m.sp>1.5?m.hd:null));
    if(st.nav!==n)return;
    if(R){toR(R);R.destName=n.R.destName;R.dLat=n.R.dLat;R.dLon=n.R.dLon;n.R=R;n.s=n.sd=0;n.offc=0;n.tx=R.px[R.px.length-1];n.ty=R.py[R.py.length-1];n.on=true;const t=R.turns[0];if(!n.walk)say('מסלול חדש. '+(t?sayD(R.cum[t.i])+' '+turnText(t):''))}
  }catch(e){}
  n.lastRR=performance.now();n.rr=false;$('gps').hidden=true}
function navUpdate(){
  const n=st.nav;if(!n)return;const R=n.R,now=performance.now();
  if(n.live){const dt=Math.min(2.5,(now-n.tFix)/1000),s=Math.min(R.total,n.s+n.v*dt);n.sd+=(s-n.sd)*.25;
    if(!n.rr){const lost=now-n.tFix>12000&&n.v>1.5;$('gps').hidden=!lost;if(lost)$('gps').textContent='אין קליטת GPS כרגע'}}
  else{n.sd=Math.min(R.total,(now-n.t0)/1000*n.dv);n.v=0;n.on=true}
  const s=n.sd;if(R.cum[R.idx]>s)R.idx=0;while(R.idx<R.px.length-2&&R.cum[R.idx+1]<=s)R.idx++;
  const f=Math.max(0,Math.min(1,(s-R.cum[R.idx])/Math.max(.01,R.cum[R.idx+1]-R.cum[R.idx])));
  n.sx=R.px[R.idx]+(R.px[R.idx+1]-R.px[R.idx])*f;n.sy=R.py[R.idx]+(R.py[R.idx+1]-R.py[R.idx])*f;
  let tg;if(n.live&&!n.on&&st.me){st.x+=(st.me.x-st.x)*.25;st.y+=(st.me.y-st.y)*.25;tg=st.me.hd!=null?st.me.hd:n.phi}
  else{st.x=n.sx;st.y=n.sy;let j=R.idx;while(j<R.px.length-2&&R.cum[j+1]<s+(n.walk?12:30))j++;tg=Math.atan2(R.px[j+1]-st.x,-(R.py[j+1]-st.y))}
  n.phi+=Math.atan2(Math.sin(tg-n.phi),Math.cos(tg-n.phi))*.22;
  $('cmp').style.transform='rotate('+Math.round(-n.phi*180/Math.PI)+'deg)';
  const kmh=n.live&&st.me?Math.round(st.me.sp*3.6):0,lv=R.lim&&R.lim[Math.min(R.lim.length-1,R.idx+1)];
  $('lim').hidden=!lv;if(lv)$('limv').textContent=lv;$('spd').hidden=!n.live||!!n.walk;$('spdv').textContent=kmh;$('spd').classList.toggle('over',!!lv&&kmh>lv+3);
  const rem=Math.max(0,R.total-s),v=Math.max(n.live?n.v:12,n.walk?1.2:6);
  let ti=0;while(ti<R.turns.length&&R.cum[R.turns[ti].i]<=s+2)ti++;const t=R.turns[ti],t2=R.turns[ti+1];
  let big,txt,rot=0;
  if(rem<=(n.walk?15:28)&&(!n.live||n.on)){
    if(!n.done){n.done=true;say(n.walk?'הגעתם למקלט':'הגעתם ליעד');ls.set('nav',null)}
    big='הגעתם';txt=n.walk?$('ntl').textContent:R.destName;$('neta').textContent='הגעתם';$('nsub').textContent=''}
  else{
    const dt=t?R.cum[t.i]-s:rem;big=fmtD(dt);
    if(t){txt=turnText(t);rot=t.a*180/Math.PI;const far=Math.max(n.walk?35:260,v*15),near=Math.max(n.walk?14:45,v*4.5);
      if(dt<near){if(!t.s2){t.s2=t.s1=1;const c=t2&&R.cum[t2.i]-R.cum[t.i]<Math.max(80,v*6);if(c)t2.s1=1;say(turnText(t)+(c?', ואז '+turnText(t2):''))}}
      else if(dt<far&&!t.s1){t.s1=1;say(sayD(dt)+', '+turnText(t))}
      if(dt>(n.walk?80:900))txt='המשיכו ישר · אחר כך '+txt,rot=0}
    else txt='המשיכו ישר עד היעד';
    const left=R.sec*rem/Math.max(1,R.total);$('neta').textContent=fmtMin(Math.max(1,Math.round(left/60)));$('nsub').textContent=n.live?'הגעה '+clock(left):'הדגמה מואצת';
    if(!n.walk)$('nad').textContent='עוד '+fmtD(rem)+(n.live?'':' · הדגמה')}
  // cameras ahead
  const live=n.live&&st.me,a=n.walk?null:live&&!n.on?camAhead(st.me):(q=>q&&{c:q.c,d:Math.max(0,q.s-s)})(R.cams.find(q=>q.s>s-10&&q.s-s<(n.live?camDist(n.v):600)));
  const c=a&&a.c,cl=c&&c[2]==='speed'?c[3]||(n.on&&lv)||0:0;camAlert($('cam'),c,c?a.d:0,cl,n.live?n.v:0);$('dark').classList.toggle('cam-on',!!c);
  $('ndist').textContent=big;$('nname').textContent=txt;$('narrow').style.transform='rotate('+Math.round(rot)+'deg)';
  if(!$('dark').hidden){$('dd').textContent=big;$('dt').textContent=txt;$('da').style.transform='rotate('+Math.round(rot)+'deg)';$('di').textContent=(c?camLine(c,a.d,cl)+' · ':'')+(n.live&&!n.walk?kmh+' קמ״ש'+(lv?' (מותר '+lv+')':'')+' · ':'')+$('neta').textContent}
  else dirty()}
function exitNav(){clearInterval(navTimer);wake(false);if(SY)SY.cancel();ls.set('nav',null);$('dark').hidden=true;st.nav=null;st.alarm=false;st.z=Math.min(st.z,15);$('gps').hidden=true;setNavUI(false)}
$('nend').onclick=exitNav;
$('bdark').onclick=()=>{$('dark').hidden=false;navUpdate()};$('dark').onclick=()=>{$('dark').hidden=true;dirty()};

/* ---------- nearest shelter, on foot ---------- */
async function shelter(){
  toast('מחפשים מקלט קרוב…',9000);let m=null,err=null;
  try{m=await Promise.race([startGPS(),new Promise((_,b)=>setTimeout(()=>b({code:3}),9000))])}catch(e){err=e}
  if(!m){$('toast').hidden=true;card('<b>צריך מיקום כדי למצוא מקלט</b><div class="why warn">'+esc(gpsMsg(err))+'</div><div class="sub">באזעקה אמיתית: היכנסו מיד למרחב המוגן הקרוב ופעלו לפי פיקוד העורף.</div>'+(err&&err.code===1?locSteps:'')+'<div class="acts"><button class="go" id="lr">לנסות שוב</button><button class="go x">סגירה</button></div>');st.lay.shel=true;dirty();$('lr').onclick=()=>err&&err.code===1?retryLoc():shelter();return}
  let R=null;try{R=await call('walk',m.lat,m.lon,null)}catch(e){}
  $('toast').hidden=true;
  let b=null,bd=1e9;for(const q of SH){const d=meters(mx(q[1]),my(q[0]),m.x,m.y);if(d<bd){bd=d;b=q}}
  if(!R||R.total>2500){card('<b>אין מקלט קרוב ברשימה שלנו</b><div class="sub">'+(b?'הקרוב ביותר ברשימה: '+esc(b[4]||b[3])+', '+esc(b[2])+', '+fmtD(bd)+' בקו ישר. ':'')+'הרשימה מכסה רק חלק מהערים.</div><div class="why warn">באזעקה אמיתית: היכנסו מיד למרחב המוגן הקרוב ופעלו לפי פיקוד העורף.</div><div class="acts"><button class="go x">סגירה</button></div>');st.lay.shel=true;dirty();return}
  b=SH[R.shel];toR(R);st.alarm=true;R.destName=b[3]||'מקלט';
  $('nsv').hidden=false;$('nsv').href='https://www.google.com/maps/@?api=1&map_action=pano&viewpoint='+b[0].toFixed(6)+','+b[1].toFixed(6);
  $('nmode').textContent='הליכה';$('ntl').textContent=b[3]||'מקלט';$('nad').textContent=(b[4]||'')+(b[2]?', '+b[2]:'');
  $('nsub2').textContent=(b[6]?'המיקום לפי כתובת, לא אומת מול העירייה.':'המיקום משוער, ייתכן שזו לא הכניסה עצמה.')+' באזעקה פעלו לפי פיקוד העורף.';
  startNav(R,true,{walk:true,shel:R.shel});st.alarm=true;say('המקלט הקרוב במרחק '+fmtD(R.total).replace('מ׳','מטר').replace('ק״מ','קילומטר')+' הליכה')}
$('bshel').onclick=shelter;

/* ---------- start ---------- */
addEventListener('resize',resize);
matchMedia('(prefers-color-scheme: dark)').addEventListener('change',()=>{readCols();dirty()});
window.__t={st,call,plan,find,view:(la,lo,z)=>{st.x=mx(lo);st.y=my(la);st.z=z;dirty()},get CAM(){return CAM},set CAM(v){CAM=v},toR};
readCols();vehBtn();muteBtn();chips();resize();frame();
if(!saved)choose(true);else if(ls.get('gps',null))startGPS().catch(e=>{if(e&&e.code===1&&$('pin').hidden)locFail(e)});
load().then(()=>{const m=/[?&]p=(-?[\d.]+),(-?[\d.]+)/.exec(location.search);
  if(m&&inIsrael(+m[1],+m[2])){centred=true;st.x=mx(+m[2]);st.y=my(+m[1]);st.z=15.5;st.pin={x:st.x,y:st.y};showPin(+m[1],+m[2],null,'הנקודה ששלחו לך');history.replaceState(null,'',location.pathname);dirty()}
  else if(!st.nav&&$('pin').hidden&&saved){offerResume();if($('pin').hidden&&!ls.get('gps',null)&&!st.me)askLoc()}
}).catch(e=>{$('load').hidden=false;$('load').innerHTML='<div>לא הצלחנו לטעון את המפה</div><small style="color:var(--ink2)">בדקו שיש אינטרנט ורעננו</small>';console.error(e)});
if('serviceWorker'in navigator&&isSecureContext)navigator.serviceWorker.register('sw.js').catch(()=>{});
})();
