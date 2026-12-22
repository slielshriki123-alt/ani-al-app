// App files: network first, so updates arrive. Map data: saved on the phone after the first load.
const APP='app-1',DATA='data-1';
self.addEventListener('install',()=>self.skipWaiting());
self.addEventListener('activate',e=>e.waitUntil(caches.keys().then(k=>Promise.all(k.filter(x=>x!==APP&&x!==DATA).map(x=>caches.delete(x)))).then(()=>self.clients.claim())));
self.addEventListener('fetch',e=>{
  const u=new URL(e.request.url);if(e.request.method!=='GET'||u.origin!==location.origin)return;
  if(u.pathname.includes('/data/')&&!u.pathname.endsWith('cameras.json')){
    e.respondWith(caches.open(DATA).then(async c=>{const h=await c.match(e.request);if(h)return h;const r=await fetch(e.request);if(r.ok)c.put(e.request,r.clone()).catch(()=>{});return r}));return}
  e.respondWith(caches.open(APP).then(async c=>{try{const r=await fetch(e.request);if(r.ok)c.put(u.pathname,r.clone()).catch(()=>{});return r}catch(x){const h=await c.match(u.pathname);if(h)return h;throw x}}));
});
