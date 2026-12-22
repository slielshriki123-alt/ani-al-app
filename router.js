/* Routing engine: runs inside a Web Worker (or Node, for tests). Coordinates are 1e-5 degree integers. */
(function(root){
const SP={car:[95,50,75,45,60,40,50,35,42,30,35,25,12,15,25,0],moto:[105,55,80,50,66,44,55,38,46,33,38,28,13,16,28,0],
  scoot:[0,0,45,40,40,30,40,30,38,28,30,25,12,15,25,0],bike:[0,0,14,12,16,14,16,14,16,14,16,16,12,12,16,11],
  rzr:[0,0,0,0,50,35,45,30,40,28,30,25,12,15,25,30],atv:[0,0,0,0,50,35,45,30,40,28,30,25,12,15,25,30]};
const OFFR={4:3,5:3,6:2.5,7:2.5,8:2.2,9:2.2,10:2,11:2.5,12:3,14:2.5,15:.7};
const MUL={scoot:{2:3,3:3},bike:{2:6,3:4,4:3.5,5:3,6:2.2,7:2,8:1.5,9:1.4,15:1.6},rzr:OFFR,atv:OFFR};
const isLink=c=>c<=9&&(c&1)===1;
let EN=null,WG=null;
const RAD=Math.PI/180,norm=a=>Math.atan2(Math.sin(a),Math.cos(a));
const dist5=(a,b)=>{const dy=(b[0]-a[0])*1.1132,dx=(b[1]-a[1])*1.1132*Math.cos((a[0]+b[0])/2e5*RAD);return Math.hypot(dx,dy)};
const bearing=(a,b)=>Math.atan2((b[1]-a[1])*Math.cos(a[0]/1e5*RAD),b[0]-a[0]);
const taker=(ab,o)=>(T,n)=>{const a=new T(ab,o,n);o+=Math.ceil(n*T.BYTES_PER_ELEMENT/4)*4;return a};

/* ---------- loading ---------- */
function initEngine(ab,names){
  const [N,E,Gn,P]=new Uint32Array(ab,0,4),tk=taker(ab,24);
  const nlat=tk(Int32Array,N),nlon=tk(Int32Array,N),nsig=tk(Uint8Array,N),ea=tk(Uint32Array,E),eb=tk(Uint32Array,E),elen=tk(Uint16Array,E),
    ecls=tk(Uint8Array,E),eflag=tk(Uint8Array,E),emax=tk(Uint8Array,E),ename=tk(Uint16Array,E),goff=tk(Uint32Array,E+1),gp=tk(Int16Array,2*Gn),pr=tk(Uint32Array,2*P);
  const adjS=new Uint32Array(N+1);for(let e=0;e<E;e++){adjS[ea[e]+1]++;adjS[eb[e]+1]++}
  for(let i=0;i<N;i++)adjS[i+1]+=adjS[i];
  const fp=adjS.slice(0,N),adj=new Uint32Array(2*E);
  for(let e=0;e<E;e++){adj[fp[ea[e]]++]=e*2;adj[fp[eb[e]]++]=e*2+1}
  const forbid=new Set();for(let i=0;i<P;i++)forbid.add(pr[2*i]*2097152+pr[2*i+1]);
  let minLat=1e9,minLon=1e9,maxLat=-1e9,maxLon=-1e9;
  for(let i=0;i<N;i++){if(nlat[i]<minLat)minLat=nlat[i];if(nlat[i]>maxLat)maxLat=nlat[i];if(nlon[i]<minLon)minLon=nlon[i];if(nlon[i]>maxLon)maxLon=nlon[i]}
  minLat-=2000;minLon-=2000;maxLat+=2000;maxLon+=2000;
  const CS=400,rows=Math.floor((maxLat-minLat)/CS)+1,cols=Math.floor((maxLon-minLon)/CS)+1;
  EN={N,E,nlat,nlon,nsig,ea,eb,elen,ecls,eflag,emax,ename,goff,gp,adjS,adj,forbid,names,minLat,minLon,CS,rows,cols,
    dist:new Float64Array(2*E+2),prev:new Int32Array(2*E+2),cache:{},rb:new Map(),rbn:0,hk:new Float64Array(1<<18),hv:new Int32Array(1<<18),hs:0};
  // grid of road segments, so that a point snaps to the road itself and not to the nearest junction
  const last=new Int32Array(rows*cols).fill(-1),gs=new Uint32Array(rows*cols+1);
  const visit=(e,f)=>{let la=nlat[ea[e]],lo=nlon[ea[e]];const step=(l2,o2)=>{
      const n=Math.max(1,Math.ceil(Math.max(Math.abs(l2-la),Math.abs(o2-lo))/(CS/2)));
      for(let k=0;k<=n;k++){const c=Math.floor((la+(l2-la)*k/n-minLat)/CS)*cols+Math.floor((lo+(o2-lo)*k/n-minLon)/CS);if(last[c]!==e){last[c]=e;f(c)}}la=l2;lo=o2};
    for(let k=goff[e];k<goff[e+1];k++)step(nlat[ea[e]]+gp[2*k],nlon[ea[e]]+gp[2*k+1]);step(nlat[eb[e]],nlon[eb[e]])};
  for(let e=0;e<E;e++)visit(e,c=>gs[c+1]++);
  for(let i=0;i<rows*cols;i++)gs[i+1]+=gs[i];
  const gf=gs.slice(0,rows*cols),ge=new Uint32Array(gs[rows*cols]);last.fill(-1);
  for(let e=0;e<E;e++)visit(e,c=>{ge[gf[c]++]=e});
  EN.gs=gs;EN.ge=ge}
function prep(key){ // 'scoot!' = same vehicle, but intercity highways are closed completely
  if(EN.cache[key])return EN.cache[key];const strict=key.endsWith('!'),k=key.replace('!','');
  const{E,ecls,eflag,emax,elen}=EN,Wc=new Float32Array(E),Wt=new Float32Array(E),sp=SP[k],mu=MUL[k]||{},motor=k!=='bike';let minr=1e9;
  for(let e=0;e<E;e++){const c=ecls[e],f=eflag[e];let v=sp[c]||0;
    if(!v||(strict&&(c===2||c===3))||(motor?(f&4):(f&8))){Wc[e]=-1;continue}
    if(motor&&emax[e]>0&&c<15)v=k==='scoot'?Math.min(emax[e]*.88,v):Math.min(emax[e]*.88,v*1.2);
    const t=elen[e]/(v/3.6);Wt[e]=t;Wc[e]=t*(mu[c]||1);const r=Wc[e]/Math.max(1,elen[e]);if(r<minr)minr=r}
  return EN.cache[key]={Wc,Wt,minr:minr*.99}}
const dirOK=(e,d)=>{const f=EN.eflag[e];return !((d===0&&(f&2))||(d===1&&(f&1)))};
const head=s=>(s&1)?EN.ea[s>>1]:EN.eb[s>>1],tail=s=>(s&1)?EN.eb[s>>1]:EN.ea[s>>1];
function geom(s){const e=s>>1,{nlat,nlon,ea,eb,goff,gp}=EN,a=ea[e],b=eb[e],r=[[nlat[a],nlon[a]]];
  for(let k=goff[e];k<goff[e+1];k++)r.push([nlat[a]+gp[2*k],nlon[a]+gp[2*k+1]]);r.push([nlat[b],nlon[b]]);if(s&1)r.reverse();return r}
const plen=p=>{let l=0;for(let i=1;i<p.length;i++)l+=dist5(p[i-1],p[i]);return l};
function cut(p,f0,f1){const L=plen(p),a=f0*L,b=f1*L,r=[];let l=0;const at=(i,d,s)=>{const f=s?d/s:0;return[p[i-1][0]+(p[i][0]-p[i-1][0])*f,p[i-1][1]+(p[i][1]-p[i-1][1])*f]};
  for(let i=1;i<p.length;i++){const s=dist5(p[i-1],p[i]);
    if(!r.length&&a<=l+s)r.push(at(i,a-l,s));
    if(r.length){if(b<=l+s){r.push(at(i,b-l,s));return r}r.push(p[i])}l+=s}
  if(!r.length)r.push(p[p.length-1]);if(r.length<2)r.push(p[p.length-1]);return r}

/* ---------- snapping ---------- */
function snap(PF,lat,lon,hd,maxM){
  const la=lat*1e5,lo=lon*1e5,kx=Math.cos(lat*RAD),{CS,rows,cols,gs,ge}=EN,cr=Math.floor((la-EN.minLat)/CS),cc=Math.floor((lo-EN.minLon)/CS);
  let best=null,bs=1e18;const seen=new Set();const R=Math.ceil(maxM/(CS*1.1132*kx));
  for(let r=0;r<=R;r++){
    for(let i=-r;i<=r;i++)for(let j=-r;j<=r;j++){if(Math.max(Math.abs(i),Math.abs(j))!==r)continue;
      const a=cr+i,b=cc+j;if(a<0||b<0||a>=rows||b>=cols)continue;const ci=a*cols+b;
      for(let q=gs[ci];q<gs[ci+1];q++){const e=ge[q];if(PF.Wc[e]<0||seen.has(e))continue;seen.add(e);
        const p=geom(e*2);let l=0;
        for(let k=1;k<p.length;k++){const ax=(p[k-1][1]-lo)*kx,ay=p[k-1][0]-la,bx=(p[k][1]-lo)*kx-ax,by=p[k][0]-la-ay,l2=bx*bx+by*by;
          let f=l2?-(ax*bx+ay*by)/l2:0;f=Math.max(0,Math.min(1,f));const d=Math.hypot(ax+bx*f,ay+by*f)*1.1132,sl=Math.sqrt(l2)*1.1132;
          let sc=d;if(hd!=null){const b0=Math.atan2(bx,by),d0=Math.abs(norm(b0-hd)),ok=(dirOK(e,0)&&d0<1.2)||(dirOK(e,1)&&Math.PI-d0<1.2);if(!ok)sc+=35}
          if(sc<bs){bs=sc;best={e,at:l+sl*f,d,la:la+(ay+by*f),lo:lo+(ax+bx*f)/kx,b:Math.atan2(bx,by)}}l+=sl}}}
    if(best&&bs<r*CS*1.1132*kx)break}
  if(!best||best.d>maxM)return null;
  best.f=Math.max(0,Math.min(1,best.at/Math.max(.01,plen(geom(best.e*2)))));return best}

/* ---------- A* over directed edges ---------- */
function hpush(k,v){const H=EN;if(H.hs===H.hk.length){const nk=new Float64Array(H.hs*2),nv=new Int32Array(H.hs*2);nk.set(H.hk);nv.set(H.hv);H.hk=nk;H.hv=nv}
  let i=H.hs++;while(i>0){const p=(i-1)>>1;if(H.hk[p]<=k)break;H.hk[i]=H.hk[p];H.hv[i]=H.hv[p];i=p}H.hk[i]=k;H.hv[i]=v}
let topk=0;
function hpop(){const H=EN,top=H.hv[0];topk=H.hk[0];const k=H.hk[--H.hs],v=H.hv[H.hs];let i=0;
  for(;;){let c=2*i+1;if(c>=H.hs)break;if(c+1<H.hs&&H.hk[c+1]<H.hk[c])c++;if(H.hk[c]>=k)break;H.hk[i]=H.hk[c];H.hv[i]=H.hv[c];i=c}
  if(H.hs>0){H.hk[i]=k;H.hv[i]=v}return top}
function search(kind,A,B,hd){
  const PF=prep(kind),{E,adjS,adj,nsig,forbid,dist,prev,nlat,nlon}=EN;
  const S=snap(PF,A[0],A[1],hd,2500),T=snap(PF,B[0],B[1],null,2500);if(!S||!T)return null;
  const cf=Math.cos(T.la/1e5*RAD)*.995,H=n=>Math.hypot((nlon[n]-T.lo)*1.1132*cf,(nlat[n]-T.la)*1.1132)*PF.minr;
  dist.fill(Infinity);prev.fill(-2);EN.hs=0;
  for(const d of[0,1]){if(!dirOK(S.e,d))continue;const s=S.e*2+d;
    const pen=hd!=null&&Math.abs(norm(S.b+(d?Math.PI:0)-hd))>1.7?45:0;
    dist[s]=PF.Wc[S.e]*(d?S.f:1-S.f)+pen;prev[s]=-1;hpush(dist[s]+H(head(s)),s);
    if(S.e===T.e&&(d?T.f<=S.f:T.f>=S.f)){const c=PF.Wc[S.e]*Math.abs(T.f-S.f)+pen;if(c<dist[2*E+d]){dist[2*E+d]=c;prev[2*E+d]=-1;hpush(c,2*E+d)}}}
  let goal=-1;
  while(EN.hs>0){const s=hpop(),f=topk;
    if(s>=2*E){goal=s;break}
    const v=head(s);if(f>dist[s]+H(v)+1e-3)continue;
    const sig=nsig[v]?8:0,e0=s>>1;
    for(let q=adjS[v];q<adjS[v+1];q++){const t=adj[q],e=t>>1;if(e===e0||PF.Wc[e]<0||!dirOK(e,t&1)||forbid.has(s*2097152+t))continue;
      if(e===T.e){const g=2*E+(t&1),c=dist[s]+sig+PF.Wc[e]*((t&1)?1-T.f:T.f);if(c<dist[g]){dist[g]=c;prev[g]=s;hpush(c,g)}}
      const nd=dist[s]+PF.Wc[e]+sig;if(nd<dist[t]){dist[t]=nd;prev[t]=s;hpush(nd+H(head(t)),t)}}}
  if(goal<0)return null;
  const seq=[T.e*2+(goal&1)];for(let s=prev[goal];s>=0;s=prev[s])seq.push(s);seq.reverse();
  return{seq,S,T,PF,direct:prev[goal]===-1}}

/* ---------- roundabouts: small one-way loops, found from their shape ---------- */
function roundabout(t){
  const memo=EN.rb.get(t>>1);if(memo!==undefined)return memo;
  const one=e=>{const f=EN.eflag[e]&3;return f===1||f===2};
  const e0=t>>1;let id=0;
  if(one(e0)&&EN.ecls[e0]<=13){let cur=t,len=0;const es=[],pts=[];
    for(let n=0;n<16&&len<330;n++){es.push(cur>>1);const g=geom(cur);len+=plen(g);for(let i=0;i<g.length-1;i++)pts.push(g[i]);
      const v=head(cur);if(v===tail(t)){let A=0,k=Math.cos(g[0][0]/1e5*RAD);const o=pts[0];
        for(let i=0;i<pts.length;i++){const a=pts[i],b=pts[(i+1)%pts.length];A+=(a[1]-o[1])*k*(b[0]-o[0])-(b[1]-o[1])*k*(a[0]-o[0])}
        A=A/2*1.1132*1.1132;if(A>0&&4*Math.PI*A/(len*len)>.8&&len>15)id=++EN.rbn;break}
      const bi=bearing(g[g.length-2],g[g.length-1]);let bt=-1,ba=9;
      for(let q=EN.adjS[v];q<EN.adjS[v+1];q++){const x=EN.adj[q];if((x>>1)===(cur>>1)||!one(x>>1)||!dirOK(x>>1,x&1))continue;const h=geom(x),a=norm(bearing(h[0],h[1])-bi);if(a<ba){ba=a;bt=x}}
      if(bt<0)break;cur=bt}
    if(id)for(const e of es)EN.rb.set(e,id)}
  if(!id)EN.rb.set(e0,0);return id}

/* ---------- route + spoken instructions ---------- */
const along=(p,m)=>{let l=0;for(let i=1;i<p.length;i++){const s=dist5(p[i-1],p[i]);if(l+s>=m&&s>0){const f=(m-l)/s;return[p[i-1][0]+(p[i][0]-p[i-1][0])*f,p[i-1][1]+(p[i][1]-p[i-1][1])*f]}l+=s}return p[p.length-1]};
function build(q){
  const{seq,S,T,PF,direct}=q,{ename,names,ecls,emax,elen,adjS,adj,nsig}=EN,n=seq.length;
  const pts=[],jx=[],lim=[],len=new Float32Array(16);let sec=0;
  seq.forEach((s,i)=>{const e=s>>1,d=s&1;let a=0,b=1;const sf=d?1-S.f:S.f,tf=d?1-T.f:T.f;
    if(i===0)a=sf;if(i===n-1)b=tf;if(direct){a=sf;b=tf}
    let g=geom(s);if(a>0||b<1)g=cut(g,a,b);
    if(i>0){jx.push(pts.length-1);g.shift();if(nsig[tail(s)])sec+=8}
    for(const x of g){pts.push(x);lim.push(emax[e])}sec+=PF.Wt[e]*Math.max(0,b-a);len[ecls[e]]+=elen[e]*Math.max(0,b-a)});
  const cum=[0];for(let i=1;i<pts.length;i++)cum.push(cum[i-1]+dist5(pts[i-1],pts[i]));
  const at=s=>{s=Math.max(0,Math.min(cum[cum.length-1],s));let a=0,b=cum.length-1;while(b-a>1){const m=(a+b)>>1;if(cum[m]<=s)a=m;else b=m}const f=(s-cum[a])/Math.max(.001,cum[b]-cum[a]);return[pts[a][0]+(pts[b][0]-pts[a][0])*f,pts[a][1]+(pts[b][1]-pts[a][1])*f]};
  const nm=e=>ename[e]?names[ename[e]-1]:'';
  const nameFrom=i=>{let l=0;for(let k=i;k<n&&l<900;k++){const e=seq[k]>>1;if(nm(e))return nm(e);if(!isLink(ecls[e])&&k>i)return'';l+=elen[e]}return''};
  const turns=[];
  for(let i=1;i<n;i++){const k=jx[i-1],c0=cum[k],e=seq[i]>>1,pe=seq[i-1]>>1;
    const rb=roundabout(seq[i]);
    if(rb){let j=i,ex=0;
      for(;j<n&&roundabout(seq[j])===rb;j++){}
      if(roundabout(seq[i-1])===rb&&i>1)continue;
      if(j>=n)continue;
      for(let m=i;m<j;m++){const v=head(seq[m]);let c=0;for(let z=adjS[v];z<adjS[v+1];z++){const x=adj[z];if(!dirOK(x>>1,x&1)||roundabout(x)===rb)continue;if(ecls[x>>1]<=12||x===seq[j])c++}
        ex+=m===j-1?1:c}
      const c1=cum[jx[j-1]],a=norm(bearing(at(c1+4),at(c1+32))-bearing(at(c0-32),at(c0-4)));
      turns.push({i:k,t:'rb',a,x:ex,n:nameFrom(j)});i=j;continue}
    const v=tail(seq[i]);if(adjS[v+1]-adjS[v]<3)continue;
    const p0=pts[k],bi=bearing(at(c0-25),p0),a=norm(bearing(p0,at(c0+25))-bi),A=Math.abs(a),cl=ecls[e],pc=ecls[pe];
    const alts=[];for(let z=adjS[v];z<adjS[v+1];z++){const x=adj[z],xe=x>>1;if(xe===e||xe===pe||!dirOK(xe,x&1))continue;if(ecls[xe]>=13&&cl<13)continue;
      alts.push({a:norm(bearing(p0,along(geom(x),25))-bi),c:ecls[xe]})}
    const same=nm(e)&&nm(e)===nm(pe),g=c=>c>>1;let ty=null,ang=a;
    if(A>2.7)ty='uturn';
    else if(A>.61){if(!alts.length&&(EN.eflag[e]&3))ty=null;else if(same&&A<1&&alts.every(x=>g(x.c)>g(cl)))ty=null;else ty='turn'}
    else{const near=alts.filter(x=>Math.abs(x.a)<.8&&Math.abs(norm(x.a-a))<1.1);
      if(near.length){const o=near.reduce((p,x)=>Math.abs(x.a)<Math.abs(p.a)?x:p);const side=a>o.a?1:-1;
        if(isLink(cl)&&!isLink(pc)&&!isLink(o.c)){ty='exit';ang=side*Math.max(.5,A)}
        else if(isLink(cl)&&isLink(pc)&&isLink(o.c)){ty='keep';ang=side*.4}
        else if(!(isLink(o.c)&&!isLink(cl))&&A>Math.abs(o.a)+.12&&g(o.c)<=g(cl)+1&&!same){ty=A>.35?'slight':'keep';ang=side*Math.max(.4,A)}}}
    if(ty)turns.push({i:k,t:ty,a:ang,n:nameFrom(i)})}
  // wide junctions are drawn as two small turns: merge them to one instruction
  for(let z=turns.length-1;z>0;z--){const p=turns[z-1],q=turns[z];if(p.t==='rb'||q.t==='rb'||p.a*q.a<0||cum[q.i]-cum[p.i]>40)continue;
    const a=p.a+q.a;p.a=a;p.n=q.n||p.n;p.t=Math.abs(a)>2.7?'uturn':(p.t==='exit'?'exit':'turn');turns.splice(z,1)}
  let road=0,busy=0,trail=0;for(let c=0;c<16;c++){if(c<=12)road+=len[c];if(c>=2&&c<=5)busy+=len[c];if(c>=14)trail+=len[c]}
  return{lat:pts.map(p=>p[0]/1e5),lon:pts.map(p=>p[1]/1e5),cum,lim,turns,total:cum[cum.length-1],sec,road,busy,fast:len[2]+len[3],trail,snap0:S.d,snap1:T.d,seq}}
function route(kind,A,B,hd){if(!EN)throw Error('engine');
  const q=search(kind,A,B,hd),R=q&&build(q);if(!R||!(kind==='scoot'||kind==='bike')||R.fast<300)return R;
  // a slow vehicle stays off fast highways, unless the way around is much longer
  const q2=search(kind+'!',A,B,hd),R2=q2&&build(q2);if(R2&&R2.snap0<R.snap0+150&&R2.snap1<R.snap1+150&&R2.total<=R.total*1.5+3000)return R2;
  R.around=R2?R2.total:0;return R}
/* which roads would a car take here that this vehicle must not / should not use */
function avoided(kind,A,B,mine){
  if(kind==='car')return null;const q=search('car',A,B,null);if(!q)return null;const used=new Set((mine||[]).map(s=>s>>1));
  const PF=prep(kind),mu=MUL[kind]||{},g=new Map();let bad=0;
  for(const s of q.seq){const e=s>>1,c=EN.ecls[e];if(used.has(e))continue;
    let why=PF.Wc[e]<0?((c<=1||kind==='bike')?'forbid':'unfit'):((kind==='scoot'||kind==='bike')&&(c===2||c===3)?'fast':null);if(!why)continue;
    bad+=EN.elen[e];const nm=EN.ename[e]?EN.names[EN.ename[e]-1]:'';if(!nm)continue;const k=nm+'|'+why,o=g.get(k)||{n:nm,why,len:0};o.len+=EN.elen[e];g.set(k,o)}
  const c=build(q);return{roads:[...g.values()].filter(o=>o.len>250).sort((a,b)=>b.len-a.len).slice(0,3),bad,sec:c.sec,total:c.total}}

/* ---------- walking graph: nearest shelter ---------- */
function initWalk(ab,SH){
  const [N,E,Gc]=new Uint32Array(ab,0,3),take=taker(ab,16);
  const nlat=take(Int32Array,N),nlon=take(Int32Array,N),ea=take(Uint32Array,E),eb=take(Uint32Array,E),ew=take(Uint32Array,E),el=take(Uint32Array,E),offs=take(Uint32Array,E+1),flat=take(Int16Array,2*Gc);
  const adjS=new Uint32Array(N+1);for(let e=0;e<E;e++){adjS[ea[e]+1]++;adjS[eb[e]+1]++}for(let i=0;i<N;i++)adjS[i+1]+=adjS[i];
  const fill=adjS.slice(0,N),adjT=new Uint32Array(2*E),adjE=new Uint32Array(2*E);
  for(let e=0;e<E;e++){let p=fill[ea[e]]++;adjT[p]=eb[e];adjE[p]=e;p=fill[eb[e]]++;adjT[p]=ea[e];adjE[p]=e}
  const grid=new Map();for(let i=0;i<N;i++){const k=Math.floor(nlat[i]/100)*100000+Math.floor(nlon[i]/100);const a=grid.get(k);a?a.push(i):grid.set(k,[i])}
  WG={N,E,nlat,nlon,ea,eb,ew,offs,flat,adjS,adjT,adjE,grid,dist:new Float64Array(N),prev:new Int32Array(N),pe:new Int32Array(N),hk:new Float64Array(2*E+16),hv:new Int32Array(2*E+16),shel:new Map(),sh:SH.map(q=>[q[0]*1e5,q[1]*1e5])};
  SH.forEach((q,i)=>{const n=walkNode(q[0],q[1],120);if(n>=0&&!WG.shel.has(n))WG.shel.set(n,i)})}
function walkNode(lat,lon,maxM){const cl=Math.floor(lat*1e3),co=Math.floor(lon*1e3),kx=Math.cos(lat*RAD);let best=-1,bd=1e18;
  for(let r=0;r<=4;r++){for(let i=-r;i<=r;i++)for(let j=-r;j<=r;j++){if(Math.max(Math.abs(i),Math.abs(j))!==r)continue;
      const a=WG.grid.get((cl+i)*100000+(co+j));if(!a)continue;
      for(const n of a){const dy=(WG.nlat[n]/1e5-lat)*111320,dx=(WG.nlon[n]/1e5-lon)*111320*kx,d=dx*dx+dy*dy;if(d<bd){bd=d;best=n}}}
    if(best>=0&&bd<(r*90)**2)break}
  return best>=0&&Math.sqrt(bd)<=maxM?best:-1}
function walk(lat,lon,only){
  if(!WG)return null;const W=WG,src=walkNode(lat,lon,300);if(src<0)return null;W.dist.fill(Infinity);W.prev.fill(-1);let sz=0,tgt=-1;
  const push=(k,v)=>{let i=sz++;while(i>0){const p=(i-1)>>1;if(W.hk[p]<=k)break;W.hk[i]=W.hk[p];W.hv[i]=W.hv[p];i=p}W.hk[i]=k;W.hv[i]=v};
  const pop=()=>{const v=W.hv[0],k=W.hk[--sz],lv=W.hv[sz];let i=0;for(;;){let c=2*i+1;if(c>=sz)break;if(c+1<sz&&W.hk[c+1]<W.hk[c])c++;if(W.hk[c]>=k)break;W.hk[i]=W.hk[c];W.hv[i]=W.hv[c];i=c}if(sz>0){W.hk[i]=k;W.hv[i]=lv}return v};
  W.dist[src]=0;push(0,src);let bc=Infinity;
  while(sz>0){const u=pop(),du=W.dist[u];if(du>=bc)break;const sh=W.shel.get(u);if(sh!==undefined&&(only==null||only===sh)){const c=du+dist5([W.nlat[u],W.nlon[u]],W.sh[sh])*1.3;if(c<bc){bc=c;tgt=u}}
    for(let p=W.adjS[u];p<W.adjS[u+1];p++){const v=W.adjT[p],e=W.adjE[p],nd=du+W.ew[e];if(nd<W.dist[v]){W.dist[v]=nd;W.prev[v]=u;W.pe[v]=e;push(nd,v)}}}
  if(tgt<0)return null;
  const sq=[];for(let n=tgt;n!==src;n=W.prev[n])sq.push([W.prev[n],W.pe[n]]);sq.reverse();
  const pts=[[W.nlat[src],W.nlon[src]]];
  for(const[from,e]of sq){const a=W.ea[e],b=W.eb[e],mid=[];for(let k=W.offs[e];k<W.offs[e+1];k++)mid.push([W.nlat[a]+W.flat[2*k],W.nlon[a]+W.flat[2*k+1]]);
    if(from!==a)mid.reverse();const en=from===a?b:a;mid.push([W.nlat[en],W.nlon[en]]);pts.push(...mid)}
  pts.unshift([lat*1e5,lon*1e5]);pts.push(W.sh[W.shel.get(tgt)]); // from the person themselves to the shelter itself
  const cum=[0];for(let i=1;i<pts.length;i++)cum.push(cum[i-1]+dist5(pts[i-1],pts[i]));
  const turns=[];for(let i=1;i<pts.length-1;i++){const a=norm(bearing(pts[i],pts[i+1])-bearing(pts[i-1],pts[i]));if(Math.abs(a)>.7&&cum[i+1]-cum[i]>8&&(!turns.length||cum[i]-cum[turns[turns.length-1].i]>12))turns.push({i,t:'turn',a,n:''})}
  return{lat:pts.map(p=>p[0]/1e5),lon:pts.map(p=>p[1]/1e5),cum,lim:null,turns,total:cum[cum.length-1],sec:cum[cum.length-1]/1.25,shel:W.shel.get(tgt)}}
const API={initEngine,initWalk,route,avoided,walk,get EN(){return EN},get WG(){return WG}};
if(typeof module!=='undefined'&&module.exports){module.exports=API;return}

/* ---------- worker side ---------- */
const gun=async u=>{const r=await fetch(u);if(!r.ok)throw Error(u+' '+r.status);return new Response(r.body.pipeThrough(new DecompressionStream('gzip'))).arrayBuffer()};
let pe=null,pw=null;
const needE=()=>pe||(pe=Promise.all([gun('data/engine.bin'),fetch('data/names.json').then(r=>r.json())]).then(([a,n])=>initEngine(a,n)).catch(e=>{pe=null;throw e}));
const needW=()=>pw||(pw=Promise.all([gun('data/walk.bin'),fetch('data/shelters.json').then(r=>r.json())]).then(([a,s])=>initWalk(a,s)).catch(e=>{pw=null;throw e}));
const OPS={engine:()=>needE().then(()=>1),walkready:()=>needW().then(()=>1),route:async(k,a,b,h)=>{await needE();return route(k,a,b,h)},
  avoided:async(k,a,b,m)=>{await needE();return avoided(k,a,b,m)},walk:async(a,o,s)=>{await needW();return walk(a,o,s)}};
root.onmessage=async e=>{const{id,op,args}=e.data;try{root.postMessage({id,ok:await OPS[op](...args)})}catch(x){root.postMessage({id,err:String(x&&x.message||x)})}};
})(typeof self!=='undefined'?self:globalThis);
