/* =====================================================================
   MALKARA TAKSİ 3D — sade taksi müdürü
   Harita: OpenStreetMap (Gezgin Moda'dan) · Araçlar: Kenney Car Kit (CC0)
   ===================================================================== */
import * as THREE from 'three';
import {GLTFLoader} from 'three/addons/loaders/GLTFLoader.js';
import {OrbitControls} from 'three/addons/controls/OrbitControls.js';
import {mergeGeometries} from 'three/addons/utils/BufferGeometryUtils.js';
import * as SkeletonUtils from 'three/addons/utils/SkeletonUtils.js';
import {EffectComposer} from 'three/addons/postprocessing/EffectComposer.js';
import {RenderPass} from 'three/addons/postprocessing/RenderPass.js';
import {ShaderPass} from 'three/addons/postprocessing/ShaderPass.js';
import {OutputPass} from 'three/addons/postprocessing/OutputPass.js';
import {HorizontalTiltShiftShader} from 'three/addons/shaders/HorizontalTiltShiftShader.js';
import {VerticalTiltShiftShader} from 'three/addons/shaders/VerticalTiltShiftShader.js';

const $=s=>document.querySelector(s);
const MOB=Math.min(innerWidth,innerHeight)<700||/iPhone|iPad|Android/i.test(navigator.userAgent);
const clamp=(v,a,b)=>Math.max(a,Math.min(b,v));
const rnd=(a,b)=>a+Math.random()*(b-a);
const pick=a=>a[Math.floor(Math.random()*a.length)];
const fmt=n=>Math.round(n).toLocaleString('tr-TR')+' TL';
const Q=new URLSearchParams(location.search);
const setLoad=(p,m)=>{$('#lbar').style.width=(p*100)+'%';if(m)$('#lmsg').textContent=m};
const frame=()=>new Promise(r=>requestAnimationFrame(()=>r()));

/* ---------- harita birimi -> metre ---------- */
const OX=100,OY=226,KM=230;
const mx=x=>(x-OX)*KM, mz=y=>(y-OY)*KM;

/* ================= YOL AĞI (metre) ================= */
const SPD={trunk:55,trunk_link:40,primary:48,secondary:45,secondary_link:35,tertiary:40,unclassified:35,residential:30,living_street:20,service:15};
const G=(()=>{const nodes=[],adj=[],key=new Map();
 const nid=(x,z)=>{const k=Math.round(x*20)+','+Math.round(z*20);let i=key.get(k);if(i===undefined){i=nodes.length;key.set(k,i);nodes.push({x,z,n:'',w:6});adj.push([])}return i};
 for(const R of MKT.R){const sp=SPD[R.t];if(!sp)continue;const w=R.w*KM;
  for(let i=0;i<R.p.length-1;i++){const a=nid(mx(R.p[i][0]),mz(R.p[i][1])),b=nid(mx(R.p[i+1][0]),mz(R.p[i+1][1]));if(a===b)continue;
   const len=Math.hypot(nodes[a].x-nodes[b].x,nodes[a].z-nodes[b].z);adj[a].push({to:b,len,sp,w});adj[b].push({to:a,len,sp,w});
   for(const q of [a,b]){if(R.n&&!nodes[q].n)nodes[q].n=R.n}}}
 const comp=new Int32Array(nodes.length).fill(-1);let best=-1,bestN=0,c=0;
 for(let s=0;s<nodes.length;s++){if(comp[s]>=0)continue;let n=0;const st=[s];comp[s]=c;while(st.length){const u=st.pop();n++;for(const e of adj[u])if(comp[e.to]<0){comp[e.to]=c;st.push(e.to)}}if(n>bestN){bestN=n;best=c}c++}
 const main=[];for(let i=0;i<nodes.length;i++)if(comp[i]===best)main.push(i);
 const inMain=new Uint8Array(nodes.length);for(const i of main)inMain[i]=1;
 const near=(x,z)=>{let bi=-1,bd=1e18;for(const i of main){const d=(nodes[i].x-x)**2+(nodes[i].z-z)**2;if(d<bd){bd=d;bi=i}}return bi};
 return {nodes,adj,main,inMain,near}})();
function route(a,b){if(a===b)return [a];const N=G.nodes,n=N.length,gs=new Float64Array(n).fill(Infinity),prev=new Int32Array(n).fill(-1),done=new Uint8Array(n),H=[];
 const push=(f,i)=>{H.push([f,i]);let k=H.length-1;while(k){const p=(k-1)>>1;if(H[p][0]<=H[k][0])break;[H[p],H[k]]=[H[k],H[p]];k=p}};
 const pop=()=>{const t=H[0],l=H.pop();if(H.length){H[0]=l;let k=0;for(;;){const a=2*k+1,b=a+1;let m=k;if(a<H.length&&H[a][0]<H[m][0])m=a;if(b<H.length&&H[b][0]<H[m][0])m=b;if(m===k)break;[H[m],H[k]]=[H[k],H[m]];k=m}}return t};
 const bx=N[b].x,bz=N[b].z,h=i=>Math.hypot(N[i].x-bx,N[i].z-bz)/55;gs[a]=0;push(h(a),a);
 while(H.length){const[,u]=pop();if(done[u])continue;if(u===b)break;done[u]=1;for(const e of G.adj[u]){const g=gs[u]+e.len/e.sp;if(g<gs[e.to]){gs[e.to]=g;prev[e.to]=u;push(g+h(e.to),e.to)}}}
 if(prev[b]<0)return null;const out=[];for(let u=b;u>=0;u=prev[u]){out.push(u);if(u===a)break}return out.reverse()}
const edge=(a,b)=>G.adj[a].find(e=>e.to===b);
function plen(p){let L=0;for(let i=1;i<p.length;i++)L+=edge(p[i-1],p[i]).len;return L}

/* ================= YERLER ================= */
const POI=MKT.L.map(l=>({n:l.n,node:G.near(mx(l.x),mz(l.y))})).filter(p=>p.node>=0);
if(!POI.some(p=>/Hastane/.test(p.n)))POI.push({n:'Malkara Devlet Hastanesi',node:G.near(2127,537)});
const POIW=p=>/Otogar|Hastane|Pazar|Belediye/i.test(p.n)?5:/Okul|Lise|Üniversite|Yüksekokul/i.test(p.n)?3:/Cami/i.test(p.n)?1.2:2;
const STANDS=[[/Malkara Otogarı/,'Otogar'],[/Hastane/,'Hastane'],[/Malkara Belediyesi/,'Belediye']].map(([re,n])=>{const p=POI.find(q=>re.test(q.n));return p&&{n,node:p.node}}).filter(Boolean);
const CEN={x:0,z:0};{let sx=0,sz=0;for(const i of G.main){sx+=G.nodes[i].x;sz+=G.nodes[i].z}CEN.x=sx/G.main.length;CEN.z=sz/G.main.length}
const homes=G.main.filter(i=>{const n=G.nodes[i];return Math.hypot(n.x-CEN.x,n.z-CEN.z)<1700&&G.adj[i].some(e=>e.sp<=35)});
const cityNodes=G.main.filter(i=>{const n=G.nodes[i];return Math.hypot(n.x-CEN.x,n.z-CEN.z)<2000});
function placeName(node){const n=G.nodes[node];let best=null,bd=130;for(const p of POI){const q=G.nodes[p.node],d=Math.hypot(q.x-n.x,q.z-n.z);if(d<bd){bd=d;best=p}}
 if(best)return best.n.replace(/^Malkara /,'');if(n.n)return n.n;
 /* en yakın isimli sokak (yol ağında birkaç adım) */const seen=new Set([node]);let fr=[node];for(let d=0;d<6;d++){const nx=[];for(const u of fr)for(const e of G.adj[u]){if(seen.has(e.to))continue;seen.add(e.to);if(G.nodes[e.to].n)return G.nodes[e.to].n+' civarı';nx.push(e.to)}fr=nx}return 'Merkez'}
function wPOI(){let s=0;for(const p of POI)s+=POIW(p);let r=Math.random()*s;for(const p of POI){r-=POIW(p);if(r<=0)return p}return POI[0]}

/* ================= SAHNE ================= */
const renderer=new THREE.WebGLRenderer({antialias:true,powerPreference:'high-performance'});
renderer.setPixelRatio(Math.min(devicePixelRatio,MOB?2:1.5));renderer.setSize(innerWidth,innerHeight);
renderer.shadowMap.enabled=true;renderer.shadowMap.type=THREE.PCFSoftShadowMap;
renderer.toneMapping=THREE.ACESFilmicToneMapping;renderer.toneMappingExposure=1.05;renderer.outputColorSpace=THREE.SRGBColorSpace;
document.body.prepend(renderer.domElement);
const scene=new THREE.Scene();
const camera=new THREE.PerspectiveCamera(45,innerWidth/innerHeight,1.5,9000);
const controls=new OrbitControls(camera,renderer.domElement);
controls.enableDamping=true;controls.dampingFactor=.08;controls.maxPolarAngle=1.38;controls.minPolarAngle=.35;controls.minDistance=14;controls.maxDistance=2600;controls.screenSpacePanning=false;controls.rotateSpeed=.6;controls.zoomSpeed=.9;
controls.touches={ONE:THREE.TOUCH.ROTATE,TWO:THREE.TOUCH.DOLLY_PAN};
const hemi=new THREE.HemisphereLight(0xf3f0ff,0xb8a98c,1.2);scene.add(hemi);
const sun=new THREE.DirectionalLight(0xfff1dc,2.2);sun.castShadow=true;const SH=MOB?1024:2048;sun.shadow.mapSize.set(SH,SH);
const sc=sun.shadow.camera;sc.left=-140;sc.right=140;sc.top=140;sc.bottom=-140;sc.near=10;sc.far=900;sun.shadow.bias=-.0004;sun.shadow.normalBias=.6;sun.shadow.radius=4;
scene.add(sun);scene.add(sun.target);
/* minyatür efekti: tilt-shift */
const rt=new THREE.WebGLRenderTarget(innerWidth*renderer.getPixelRatio(),innerHeight*renderer.getPixelRatio(),{type:THREE.HalfFloatType,samples:4});
const composer=new EffectComposer(renderer,rt);composer.addPass(new RenderPass(scene,camera));
const hT=new ShaderPass(HorizontalTiltShiftShader),vT=new ShaderPass(VerticalTiltShiftShader);hT.uniforms.r.value=vT.uniforms.r.value=.52;composer.addPass(hT);composer.addPass(vT);composer.addPass(new OutputPass());
function tilt(d){const k=clamp((d-40)/500,.15,1)*(MOB?2.2:3);hT.uniforms.h.value=k/innerWidth;vT.uniforms.v.value=k/innerHeight}
scene.fog=new THREE.Fog(0xc9d3dc,900,4200);scene.background=new THREE.Color(0xc9d3dc);

/* ---------- dokular ---------- */
function windowTex(lit){const S=512,N=8,cv=document.createElement('canvas');cv.width=cv.height=S;const c=cv.getContext('2d'),u=S/N;
 c.fillStyle=lit?'#000':'#fff';c.fillRect(0,0,S,S);const r=seeded(11);
 for(let i=0;i<N;i++)for(let j=0;j<N;j++){const x=i*u,y=j*u,on=r()<.4;
  if(lit){if(on){c.fillStyle=r()<.5?'#ffd08a':'#ffb65c';c.fillRect(x+u*.3,y+u*.32,u*.4,u*.46)}}
  else{c.fillStyle='#9aa8b6';c.fillRect(x+u*.3,y+u*.32,u*.4,u*.46);c.fillStyle='#c4ccd4';c.fillRect(x+u*.3,y+u*.32,u*.4,u*.1);c.fillStyle='#e4ddd2';c.fillRect(x+u*.27,y+u*.78,u*.46,u*.05)}}
 const t=new THREE.CanvasTexture(cv);t.wrapS=t.wrapT=THREE.RepeatWrapping;t.colorSpace=THREE.SRGBColorSpace;t.anisotropy=renderer.capabilities.getMaxAnisotropy();return t}
function glowTex(){const cv=document.createElement('canvas');cv.width=cv.height=64;const c=cv.getContext('2d'),g=c.createRadialGradient(32,32,0,32,32,32);g.addColorStop(0,'rgba(255,255,255,1)');g.addColorStop(.25,'rgba(255,240,200,.6)');g.addColorStop(1,'rgba(255,220,150,0)');c.fillStyle=g;c.fillRect(0,0,64,64);return new THREE.CanvasTexture(cv)}
const GLOW=glowTex();

/* ---------- geometri yardımcıları ---------- */
function ribbon(pts,hw,y,out){/* pts:[[x,z]] */const P=out.p,I=out.i;
 for(let i=0;i<pts.length-1;i++){const [ax,az]=pts[i],[bx,bz]=pts[i+1],dx=bx-ax,dz=bz-az,L=Math.hypot(dx,dz);if(L<.01)continue;const nx=-dz/L*hw,nz=dx/L*hw,b=P.length/3;
  P.push(ax+nx,y,az+nz, ax-nx,y,az-nz, bx-nx,y,bz-nz, bx+nx,y,bz+nz);I.push(b,b+2,b+1,b,b+3,b+2)}
 for(const [x,z] of pts){const b=P.length/3,n=10;P.push(x,y,z);for(let k=0;k<n;k++){const a=k/n*Math.PI*2;P.push(x+Math.cos(a)*hw,y,z+Math.sin(a)*hw)}for(let k=0;k<n;k++)I.push(b,b+1+((k+1)%n),b+1+k)}}
function geo(o,col){const g=new THREE.BufferGeometry();g.setAttribute('position',new THREE.Float32BufferAttribute(o.p,3));g.setIndex(o.i);if(o.c)g.setAttribute('color',new THREE.Float32BufferAttribute(o.c,3));if(o.uv)g.setAttribute('uv',new THREE.Float32BufferAttribute(o.uv,2));g.computeVertexNormals();return g}
const flatMat=(color,off=0)=>new THREE.MeshLambertMaterial({color,polygonOffset:true,polygonOffsetFactor:-off,polygonOffsetUnits:-off*2});

const loader=new GLTFLoader();
let WINMAT=null;
/* bina ızgarası: ağaç/yaya çakışma kontrolü */
const BG=new Map(),BC=40;
function addBld(r){let x0=1e9,z0=1e9,x1=-1e9,z1=-1e9;for(const [x,z] of r){x0=Math.min(x0,x);x1=Math.max(x1,x);z0=Math.min(z0,z);z1=Math.max(z1,z)}const o={r,x0,z0,x1,z1};
 for(let i=Math.floor(x0/BC);i<=Math.floor(x1/BC);i++)for(let j=Math.floor(z0/BC);j<=Math.floor(z1/BC);j++){const k=i+','+j;if(!BG.has(k))BG.set(k,[]);BG.get(k).push(o)}}
function inPoly(x,z,r){let c=false;for(let i=0,j=r.length-1;i<r.length;j=i++){const [xi,zi]=r[i],[xj,zj]=r[j];if(((zi>z)!==(zj>z))&&(x<(xj-xi)*(z-zi)/(zj-zi)+xi))c=!c}return c}
function blocked(x,z,pad=2.5){const L=BG.get(Math.floor(x/BC)+','+Math.floor(z/BC));if(!L)return false;for(const o of L){if(x<o.x0-pad||x>o.x1+pad||z<o.z0-pad||z>o.z1+pad)continue;if(inPoly(x,z,o.r))return true;
 if(inPoly(x+pad,z,o.r)||inPoly(x-pad,z,o.r)||inPoly(x,z+pad,o.r)||inPoly(x,z-pad,o.r))return true}return false}

async function buildCity(){
 /* zemin */
 const ground=new THREE.Mesh(new THREE.PlaneGeometry(20000,20000),new THREE.MeshLambertMaterial({color:0xb4c58e}));ground.rotation.x=-Math.PI/2;ground.receiveShadow=true;scene.add(ground);
 const town=new THREE.Mesh(new THREE.CircleGeometry(1,64),new THREE.MeshLambertMaterial({color:0xe6dfcd,polygonOffset:true,polygonOffsetFactor:-1,polygonOffsetUnits:-1}));town.rotation.x=-Math.PI/2;town.scale.set(2800,2300,1);town.position.set(CEN.x,.02,CEN.z);town.receiveShadow=true;scene.add(town);
 setLoad(.15,'Parklar ve meydanlar');await frame();
 /* arazi kullanımı */
 const LU={p:[],i:[],c:[]};const col=new THREE.Color();
 for(const A of MKT.A){if(A.big||A.p.length<4)continue;const ctr=A.p.slice(0,-1).map(q=>new THREE.Vector2(mx(q[0]),mz(q[1])));if(ctr.length<3)continue;
  let tris;try{tris=THREE.ShapeUtils.triangulateShape(ctr,[])}catch(e){continue}
  col.set(A.c);const hsl={};col.getHSL(hsl);if(/park|garden|grass|pitch|forest|playground|cemetery|orchard|farmland/.test(A.t))col.setHSL(.24,.38,.6);else if(/residential/.test(A.t))continue;else col.setHSL(.11,.18,.85);
  const b=LU.p.length/3;for(const v of ctr){LU.p.push(v.x,.06,v.y);LU.c.push(col.r,col.g,col.b)}for(const t of tris)LU.i.push(b+t[0],b+t[2],b+t[1])}
 const lu=new THREE.Mesh(geo(LU),new THREE.MeshLambertMaterial({vertexColors:true,polygonOffset:true,polygonOffsetFactor:-2,polygonOffsetUnits:-2}));lu.receiveShadow=true;scene.add(lu);
 setLoad(.3,'Yollar asfaltlanıyor');await frame();
 /* yollar */
 const curb={p:[],i:[]},asph={p:[],i:[]},mark={p:[],i:[]},water={p:[],i:[]},foot={p:[],i:[]};
 for(const R of MKT.R){const pts=R.p.map(q=>[mx(q[0]),mz(q[1])]);if(pts.length<2)continue;
  if(R.t==='water'){ribbon(pts,2.2,.07,water);continue}
  if(R.t==='footway'||R.t==='steps'||R.t==='pedestrian'||R.t==='track'){ribbon(pts,1,.08,foot);continue}
  const w=Math.max(4,R.w*KM*.8);ribbon(pts,w/2+1.6,.1,curb);ribbon(pts,w/2,.14,asph);
  if(/^(trunk|primary|secondary)/.test(R.t)&&w>8){/* orta şerit kesik çizgi */let carry=0;for(let i=0;i<pts.length-1;i++){const [ax,az]=pts[i],[bx,bz]=pts[i+1],L=Math.hypot(bx-ax,bz-az);if(L<.1)continue;const ux=(bx-ax)/L,uz=(bz-az)/L;
   for(let s=carry;s<L;s+=9){const e=Math.min(L,s+4);ribbon([[ax+ux*s,az+uz*s],[ax+ux*e,az+uz*e]],.12,.17,mark)}carry=(Math.ceil((L-carry)/9)*9+carry)-L}}}
 const add=(o,m,rs=true)=>{if(!o.p.length)return;const me=new THREE.Mesh(geo(o),m);me.receiveShadow=rs;scene.add(me);return me};
 add(water,flatMat(0x8ec3e6,3));add(foot,flatMat(0xefe9dc,3));add(curb,flatMat(0xf1ece0,4));add(asph,flatMat(0x8e939c,5));add(mark,new THREE.MeshBasicMaterial({color:0xf2f2ee,polygonOffset:true,polygonOffsetFactor:-6,polygonOffsetUnits:-12}),false);
 setLoad(.5,'Binalar yükseliyor');await frame();
 /* binalar: minyatür maket görünümü */
 const W={p:[],i:[],c:[],uv:[]},Rf={p:[],c:[]};const cW=new THREE.Color(),cR=new THREE.Color(),cB=new THREE.Color();let cnt=0;const domes=[];const rr=seeded(5);
 const WALL=['#f4eadb','#efe1c8','#f6f0e6','#eadccb','#f3e4cf','#e8e2d7','#f1dac3','#e2e6df','#f0e7da','#ecd9bf','#f5e6d6'];
 const ROOF=['#c8664a','#bd5a41','#d0724f','#b8523c','#c96a4e'];
 const tri=(a,b,c,col)=>{Rf.p.push(a[0],a[1],a[2],b[0],b[1],b[2],c[0],c[1],c[2]);for(let k=0;k<3;k++)Rf.c.push(col.r,col.g,col.b)};
 for(const b of MKT.B){let ring=b.p.map(q=>[mx(q[0]),mz(q[1])]);if(ring.length>1&&Math.hypot(ring[0][0]-ring[ring.length-1][0],ring[0][1]-ring[ring.length-1][1])<.01)ring.pop();if(ring.length<3)continue;
  let H=Math.max(3.2,b.h*KM);addBld(ring);
  /* yönlü sınırlayıcı kutu */
  let area=0;for(let k=0;k<ring.length;k++){const [x1,z1]=ring[k],[x2,z2]=ring[(k+1)%ring.length];area+=x1*z2-x2*z1}area=Math.abs(area/2);
  let best=null;for(let k=0;k<ring.length;k++){const [x1,z1]=ring[k],[x2,z2]=ring[(k+1)%ring.length],L=Math.hypot(x2-x1,z2-z1);if(L<.5)continue;const ux=(x2-x1)/L,uz=(z2-z1)/L;let a0=1e9,a1=-1e9,b0=1e9,b1=-1e9;
   for(const [x,z] of ring){const pa=x*ux+z*uz,pb=-x*uz+z*ux;a0=Math.min(a0,pa);a1=Math.max(a1,pa);b0=Math.min(b0,pb);b1=Math.max(b1,pb)}const A=(a1-a0)*(b1-b0);if(!best||A<best.A)best={A,ux,uz,a0,a1,b0,b1}}
  const house=best&&area/best.A>.78&&(b.top||H<8.5||area<140)&&!b.kind;
  const flat=!house;const civic=/school|hospital|university/.test(b.kind||'');
  cW.set(b.kind==='cami'?'#f4f1ea':WALL[Math.floor(rr()*WALL.length)]);
  const top=H+(flat?.7:0);let u=0;const n=ring.length;
  for(let k=0;k<n;k++){const [ax,az]=ring[k],[bx,bz]=ring[(k+1)%n],L=Math.hypot(bx-ax,bz-az);if(L<.05)continue;const base=W.p.length/3;
   const fl=Math.max(1,Math.round(H/3.1)),v1=fl;W.p.push(ax,0,az, bx,0,bz, bx,H,bz, ax,H,az);const u0=Math.round(u/3.4),u1=u0+Math.max(1,Math.round(L/3.4));W.uv.push(u0,0,u1,0,u1,v1,u0,v1);u+=L;
   cB.copy(cW).multiplyScalar(.74);W.c.push(cB.r,cB.g,cB.b,cB.r,cB.g,cB.b,cW.r,cW.g,cW.b,cW.r,cW.g,cW.b);
   if(b.sg>0)W.i.push(base,base+1,base+2,base,base+2,base+3);else W.i.push(base,base+2,base+1,base,base+3,base+2);
   if(top>H){const pb=W.p.length/3;W.p.push(ax,H,az, bx,H,bz, bx,top,bz, ax,top,az);for(let q=0;q<4;q++){W.uv.push(.04,7.96);W.c.push(cW.r*.95,cW.g*.95,cW.b*.95)}
    if(b.sg>0)W.i.push(pb,pb+1,pb+2,pb,pb+2,pb+3);else W.i.push(pb,pb+2,pb+1,pb,pb+3,pb+2)}}
  if(house){/* kırma kiremit çatı */cR.set(ROOF[Math.floor(rr()*ROOF.length)]);const B=best,o=.35,a0=B.a0-o,a1=B.a1+o,b0=B.b0-o,b1=B.b1+o;let La=a1-a0,Lb=b1-b0;
   const P=(pa,pb,y)=>[pa*B.ux-pb*B.uz,y,pa*B.uz+pb*B.ux];const rh=Math.min(La,Lb)*.38;
   const c00=P(a0,b0,H),c10=P(a1,b0,H),c11=P(a1,b1,H),c01=P(a0,b1,H);
   if(La>=Lb){const m=(b0+b1)/2,r0=P(a0+Lb/2,m,H+rh),r1=P(a1-Lb/2,m,H+rh);tri(c00,r0,c10,cR);tri(c10,r0,r1,cR);tri(c11,r1,c01,cR);tri(c01,r1,r0,cR);tri(c01,r0,c00,cR.clone().multiplyScalar(.93));tri(c10,r1,c11,cR.clone().multiplyScalar(.93))}
   else{const m=(a0+a1)/2,r0=P(m,b0+La/2,H+rh),r1=P(m,b1-La/2,H+rh);tri(c00,c10,r0,cR);tri(c10,c11,r1,cR);tri(c10,r1,r0,cR);tri(c11,c01,r1,cR);tri(c01,c00,r0,cR);tri(c01,r0,r1,cR)}}
  else{cR.setRGB(.83,.8,.75);if(civic)cR.setRGB(.78,.8,.82);const ctr=ring.map(q=>new THREE.Vector2(q[0],q[1]));let tris;try{tris=THREE.ShapeUtils.triangulateShape(ctr,[])}catch(e){tris=[]}
   for(const t of tris){const A=ring[t[0]],B2=ring[t[1]],C=ring[t[2]];tri([A[0],H,A[1]],[C[0],H,C[1]],[B2[0],H,B2[1]],cR)}}
  if(b.kind==='cami')domes.push({x:mx(b.cx),z:mz(b.cy),r:Math.sqrt(b.A)*.22,H});
  if(++cnt%800===0){setLoad(.5+.3*cnt/MKT.B.length);await frame()}}
 const wt=windowTex(false),lt=windowTex(true);for(const t of [wt,lt])t.repeat.set(1/8,1/8);
 WINMAT=new THREE.MeshLambertMaterial({vertexColors:true,map:wt,emissiveMap:lt,emissive:0xffffff,emissiveIntensity:0,side:THREE.DoubleSide});
 const walls=new THREE.Mesh(geo(W),WINMAT);walls.castShadow=true;walls.receiveShadow=true;scene.add(walls);
 const rg=new THREE.BufferGeometry();rg.setAttribute('position',new THREE.Float32BufferAttribute(Rf.p,3));rg.setAttribute('color',new THREE.Float32BufferAttribute(Rf.c,3));rg.computeVertexNormals();
 const roofs=new THREE.Mesh(rg,new THREE.MeshLambertMaterial({vertexColors:true,side:THREE.DoubleSide,flatShading:true}));roofs.castShadow=true;roofs.receiveShadow=true;scene.add(roofs);
 /* camiler: kubbe + minare */
 const dm=new THREE.MeshLambertMaterial({color:0xbfcbd8}),wm=new THREE.MeshLambertMaterial({color:0xf3efe6});const dg=[],mg=[],cg=[];
 for(const d of domes){const s=new THREE.SphereGeometry(d.r,20,10,0,Math.PI*2,0,Math.PI/2);s.translate(d.x,d.H,d.z);dg.push(s);
  const mh=d.H*2.4+8,c=new THREE.CylinderGeometry(.9,1.1,mh,10);c.translate(d.x+d.r*1.6,mh/2,d.z);mg.push(c);const k=new THREE.ConeGeometry(1.2,5,10);k.translate(d.x+d.r*1.6,mh+2.5,d.z);cg.push(k)}
 if(dg.length){const a=new THREE.Mesh(mergeGeometries(dg),dm),b2=new THREE.Mesh(mergeGeometries(mg),wm),c2=new THREE.Mesh(mergeGeometries(cg),dm);for(const m of [a,b2,c2]){m.castShadow=true;scene.add(m)}}
 /* ağaçlar: parklarda basit, düşük poligon (yeşil alanı canlandırmak için) */
 setLoad(.85,'Araçlar hazırlanıyor');await frame();
}

/* ================= AĞAÇLAR (Kenney Nature Kit) ================= */
async function plantTrees(){const names=['tree_default','tree_oak','tree_detailed','tree_fat'];const T={};
 await Promise.all(names.map(n=>new Promise(res=>loader.load('models/doga/'+n+'.glb',g=>{g.scene.updateMatrixWorld(true);const box=new THREE.Box3().setFromObject(g.scene);const parts=[];g.scene.traverse(o=>{if(o.isMesh)parts.push({geo:o.geometry,mat:o.material,m:o.matrixWorld.clone()})});T[n]={parts,h:box.max.y-box.min.y,y0:box.min.y};res()},undefined,()=>res()))));
 const spots=[];const r=seeded(91);
 /* sokak kenarları */
 for(const R of MKT.R){if(!/residential|tertiary|secondary|living_street|unclassified|primary/.test(R.t))continue;const w=Math.max(4,R.w*KM*.95),off=w/2+2.6;const pts=R.p.map(q=>[mx(q[0]),mz(q[1])]);
  for(let i=0;i<pts.length-1;i++){const [ax,az]=pts[i],[bx,bz]=pts[i+1],L=Math.hypot(bx-ax,bz-az);if(L<14)continue;const ux=(bx-ax)/L,uz=(bz-az)/L;
   for(let t=7+r()*6;t<L-7;t+=16+r()*14){for(const sd of [1,-1]){if(r()<.35)continue;const x=ax+ux*t-uz*off*sd,z=az+uz*t+ux*off*sd;if(Math.hypot(x-CEN.x,z-CEN.z)>2600)continue;if(!blocked(x,z,2.2))spots.push([x,z,.8+r()*.5])}}}}
 /* parklar */
 for(const A of MKT.A){if(A.big||!/park|garden|grass|forest|cemetery|orchard|playground/.test(A.t))continue;const ring=A.p.map(q=>[mx(q[0]),mz(q[1])]);let x0=1e9,z0=1e9,x1=-1e9,z1=-1e9;for(const [x,z] of ring){x0=Math.min(x0,x);x1=Math.max(x1,x);z0=Math.min(z0,z);z1=Math.max(z1,z)}
  const area=(x1-x0)*(z1-z0),n=Math.min(160,Math.floor(area/(A.t==='forest'?60:180)));for(let k=0;k<n;k++){const x=x0+r()*(x1-x0),z=z0+r()*(z1-z0);if(inPoly(x,z,ring)&&!blocked(x,z,1.5))spots.push([x,z,.9+r()*.7])}}
 const lim=MOB?1800:3500;if(spots.length>lim){for(let i=spots.length-1;i>0;i--){const j=Math.floor(r()*(i+1));[spots[i],spots[j]]=[spots[j],spots[i]]}spots.length=lim}
 const by={};for(const sp of spots){const n=names[Math.floor(r()*names.length)];(by[n]=by[n]||[]).push(sp)}
 const M4=new THREE.Matrix4(),Qt=new THREE.Quaternion(),V=new THREE.Vector3(),Sc=new THREE.Vector3(),UP=new THREE.Vector3(0,1,0);
 for(const n in by){const t=T[n];if(!t)continue;const L=by[n];const base=6.2/t.h;
  for(const part of t.parts){const im=new THREE.InstancedMesh(part.geo,part.mat,L.length);im.castShadow=true;im.receiveShadow=true;
   L.forEach((sp,i)=>{Qt.setFromAxisAngle(UP,r()*6.28);const s=base*sp[2];Sc.set(s,s,s);V.set(sp[0],-t.y0*s,sp[1]);M4.compose(V,Qt,Sc).multiply(part.m);im.setMatrixAt(i,M4)});scene.add(im)}}}

/* ================= YAYALAR (Kenney Mini Characters) ================= */
const PEOPLE={list:[],walkers:[]};
async function loadPeople(){const names=['male-a','male-b','male-c','female-a','female-b','female-c'];
 await Promise.all(names.map(n=>new Promise(res=>loader.load('models/kisi/character-'+n+'.gltf',g=>{const box=new THREE.Box3().setFromObject(g.scene);const h=box.max.y-box.min.y;
  g.scene.traverse(o=>{if(o.isMesh){o.castShadow=true;o.frustumCulled=false}});PEOPLE.list.push({scene:g.scene,anims:g.animations,s:1.65/h,y0:box.min.y});res()},undefined,()=>res()))))}
function makePerson(anim='walk'){if(!PEOPLE.list.length)return null;const P=pick(PEOPLE.list);const o=SkeletonUtils.clone(P.scene);o.scale.setScalar(P.s);o.position.y=-P.y0*P.s;const g=new THREE.Group();g.add(o);scene.add(g);
 const mixer=new THREE.AnimationMixer(o);const clip=P.anims.find(a=>a.name===anim)||P.anims[0];const act=mixer.clipAction(clip);act.play();act.time=Math.random()*clip.duration;return {g,mixer,anims:P.anims,act,
  play(n){const c=this.anims.find(a=>a.name===n);if(!c)return;const a2=this.mixer.clipAction(c);if(a2===this.act)return;a2.reset().play();this.act.crossFadeTo(a2,.25,false);this.act=a2}}}
class Walker{constructor(node){this.p=makePerson('walk');this.node=node;const n=G.nodes[node];this.x=n.x;this.z=n.z;this.side=Math.random()<.5?1:-1;this.newGoal()}
 newGoal(){let t,k=0;do{t=pick(cityNodes);k++}while(Math.hypot(G.nodes[t].x-this.x,G.nodes[t].z-this.z)>500&&k<20);this.path=route(this.node,t);this.pi=0;this.seg=0;if(!this.path||this.path.length<2)this.path=null}
 step(dt){if(!this.p)return;this.p.mixer.update(dt);if(!this.path){this.newGoal();return}
  const N=G.nodes,A=N[this.path[this.pi]],B=N[this.path[this.pi+1]],e=edge(this.path[this.pi],this.path[this.pi+1]);this.seg+=1.35*dt;
  if(this.seg>=e.len){this.seg=0;this.pi++;this.node=this.path[this.pi];if(this.pi>=this.path.length-1){this.path=null;return}return}
  const f=this.seg/e.len,dx=(B.x-A.x)/e.len,dz=(B.z-A.z)/e.len,off=(Math.max(4,e.w*KM*.95)/2+1.4)*this.side;const tx=A.x+(B.x-A.x)*f-dz*off,tz=A.z+(B.z-A.z)*f+dx*off;
  const k=1-Math.exp(-dt*6);this.x+=(tx-this.x)*k;this.z+=(tz-this.z)*k;this.p.g.position.set(this.x,0,this.z);const th=Math.atan2(dx,dz);let d=th-this.p.g.rotation.y;while(d>Math.PI)d-=2*Math.PI;while(d<-Math.PI)d+=2*Math.PI;this.p.g.rotation.y+=d*Math.min(1,dt*6)}}
function spawnWalkers(n){const near=cityNodes.filter(i=>Math.hypot(G.nodes[i].x-CEN.x,G.nodes[i].z-CEN.z)<1100);for(let i=0;i<n;i++)PEOPLE.walkers.push(new Walker(pick(near)))}
/* bekleyen yolcu */
let PAXM=null;
function showPax(node){hidePax();const n=G.nodes[node];const p=makePerson('idle');if(!p)return;let x=n.x,z=n.z;const e=G.adj[node][0];if(e){const m=G.nodes[e.to],L=Math.hypot(m.x-n.x,m.z-n.z)||1,dx=(m.x-n.x)/L,dz=(m.z-n.z)/L,off=Math.max(4,e.w*KM*.95)/2+1.3;x-=dz*off;z+=dx*off;p.g.rotation.y=Math.atan2(dz,-dx)}
 p.g.position.set(x,0,z);PAXM={p,t:0}}
function hidePax(){if(!PAXM)return;scene.remove(PAXM.p.g);PAXM=null}

/* ================= ARAÇ MODELLERİ ================= */
const MODELS={};
async function loadModels(){const names=['taxi','sedan','van','suv','hatchback-sports','delivery'];
 await Promise.all(names.map(n=>new Promise((res)=>loader.load('models/'+n+'.glb',g=>{const root=g.scene;const box=new THREE.Box3().setFromObject(root),size=box.getSize(new THREE.Vector3());
  const L=Math.max(size.x,size.z),s=4.5/L;root.scale.setScalar(s);
  /* uzun eksen Z mi X mi? araç +Z'ye bakar kabul */
  MODELS[n]={root,s,along:size.z>=size.x?'z':'x',minY:box.min.y*s};root.traverse(o=>{if(o.isMesh){o.castShadow=true;o.receiveShadow=false}});res()},undefined,()=>res()))))}
function makeCar(kind){const M=MODELS[kind]||MODELS.sedan;const g=new THREE.Group();const m=M.root.clone(true);m.position.y=-M.minY;
 if(M.along==='x')m.rotation.y=Math.PI/2;g.add(m);const wheels=[];m.traverse(o=>{if(/wheel/i.test(o.name))wheels.push(o)});
 /* far ve stop ışıkları (gece) */
 const lights=new THREE.Group();const mkS=(c,x,y,z,s)=>{const sp=new THREE.Sprite(new THREE.SpriteMaterial({map:GLOW,color:c,blending:THREE.AdditiveBlending,depthWrite:false,transparent:true}));sp.position.set(x,y,z);sp.scale.set(s,s,s);lights.add(sp)};
 mkS(0xfff4d6,.65,.65,2.25,1.6);mkS(0xfff4d6,-.65,.65,2.25,1.6);mkS(0xff3030,.6,.7,-2.25,.9);mkS(0xff3030,-.6,.7,-2.25,.9);
 const beam=new THREE.Mesh(new THREE.PlaneGeometry(5,14),new THREE.MeshBasicMaterial({map:beamTex(),transparent:true,blending:THREE.AdditiveBlending,depthWrite:false,color:0xffe9b8}));beam.rotation.x=-Math.PI/2;beam.position.set(0,.2,9);lights.add(beam);
 lights.visible=false;g.add(lights);scene.add(g);return {g,wheels,lights}}
let _beam=null;function beamTex(){if(_beam)return _beam;const cv=document.createElement('canvas');cv.width=64;cv.height=128;const c=cv.getContext('2d');const g=c.createLinearGradient(0,128,0,0);g.addColorStop(0,'rgba(255,255,255,.55)');g.addColorStop(1,'rgba(255,255,255,0)');c.fillStyle=g;c.beginPath();c.moveTo(26,128);c.lineTo(38,128);c.lineTo(64,0);c.lineTo(0,0);c.fill();_beam=new THREE.CanvasTexture(cv);return _beam}

/* ================= SÜRÜŞ ================= */
class Car{constructor(kind,node){this.v=makeCar(kind);this.node=node;this.path=null;this.pi=0;this.seg=0;this.speed=0;this.wait=0;
  const n=G.nodes[node];this.x=n.x;this.z=n.z;this.h=Math.random()*6.28;this.v.g.position.set(n.x,0,n.z);this.dist=0}
 go(target){if(target===this.node){this.path=null;return false}const p=route(this.node,target);if(!p||p.length<2){this.path=null;return false}this.path=p;this.pi=0;this.seg=0;this.total=plen(p);this.done=0;return true}
 step(dt){/* döner: true -> varış */
  if(this.wait>0){this.wait-=dt;this.speed=0;this.pose(dt);return false}
  if(!this.path){this.speed=Math.max(0,this.speed-6*dt);this.pose(dt);return false}
  const N=G.nodes,a=N[this.path[this.pi]],b=N[this.path[this.pi+1]],e=edge(this.path[this.pi],this.path[this.pi+1]);
  const L=e.len,rem=L-this.seg;let vmax=e.sp/3.6;
  /* virajda yavaşla */
  if(this.pi+2<this.path.length){const c=N[this.path[this.pi+2]];const a1=Math.atan2(b.z-a.z,b.x-a.x),a2=Math.atan2(c.z-b.z,c.x-b.x);let d=Math.abs(a2-a1);if(d>Math.PI)d=2*Math.PI-d;if(d>.5&&rem<25)vmax=Math.min(vmax,clamp(13-d*5,4,vmax))}
  else if(rem+0<30)vmax=Math.min(vmax,Math.max(2.5,rem*.35));
  this.speed+=clamp(vmax-this.speed,-5*dt,2.6*dt);let mv=this.speed*dt;this.done+=mv;this.dist+=mv;
  while(mv>0&&this.path){const a0=N[this.path[this.pi]],b0=N[this.path[this.pi+1]],L0=edge(this.path[this.pi],this.path[this.pi+1]).len,r0=L0-this.seg;
   if(mv<r0){this.seg+=mv;mv=0}else{mv-=r0;this.seg=0;this.pi++;this.node=this.path[this.pi];if(this.pi>=this.path.length-1){this.path=null;this.pose(dt);return true}}}
  this.pose(dt);return false}
 pose(dt){const N=G.nodes;let tx=this.x,tz=this.z,th=this.h;
  if(this.path){const A=N[this.path[this.pi]],B=N[this.path[this.pi+1]],e=edge(this.path[this.pi],this.path[this.pi+1]),L=e.len,f=this.seg/L,dx=(B.x-A.x)/L,dz=(B.z-A.z)/L;
   const off=clamp(e.w*KM*.25,1.6,3.2);tx=A.x+(B.x-A.x)*f-dz*off;tz=A.z+(B.z-A.z)*f+dx*off;th=Math.atan2(dx,dz)}
  else{const n=N[this.node];if(Math.hypot(n.x-this.x,n.z-this.z)>40){tx=n.x;tz=n.z}}
  const k=1-Math.exp(-dt*9);this.x+=(tx-this.x)*k;this.z+=(tz-this.z)*k;let d=th-this.h;while(d>Math.PI)d-=2*Math.PI;while(d<-Math.PI)d+=2*Math.PI;this.h+=d*Math.min(1,dt*6);
  this.v.g.position.set(this.x,0,this.z);this.v.g.rotation.y=this.h;for(const w of this.v.wheels)w.rotation.x+=this.speed*dt/.35}}

/* ================= OYUN DURUMU ================= */
const SKEY='malkaraTaksi3d.v1';
const DRV=['Ahmet','Mehmet','Mustafa','Hasan','Hüseyin','İbrahim','Ali','Osman','Murat','Ramazan','Erkan','Serkan','Yusuf','Emre','Kemal','Cengiz','Tuncay','Levent'];
const PAX=['Ayşe','Fatma','Emine','Zeynep','Elif','Merve','Selin','Ahmet','Mehmet','Ali','Can','Burak','Deniz','Ece','Kerem','Okan','Sinan','Tolga','Nur','İrem','Berk','Umut','Eda','Seda','Yasin','Gül','Cem','Hacer','Recep','Sevgi'];
const OPEN=75,PERKM=55;const taxiCost=n=>Math.round(15000*Math.pow(1.6,Math.max(0,n-2))/500)*500;
let S;try{S=JSON.parse(localStorage.getItem(SKEY))}catch(e){}
const newT=i=>{let p;do{p='59 T '+(1000+Math.floor(Math.random()*8999))}while(S&&S.taxis.some(t=>t.p===p));return {p,d:DRV[(Math.random()*DRV.length)|0],st:i%STANDS.length,trips:0}};
if(!S||!Array.isArray(S.taxis)){S={money:0,taxis:[],seen:false,trips:0};S.taxis.push(newT(0),newT(1))}
const save=()=>{try{localStorage.setItem(SKEY,JSON.stringify(S))}catch(e){}};

const TAXIS=[],TRAFFIC=[];let CALL=null,QUEUE=[],follow=null,camMode='follow';
function spawnTaxi(t){const c=new Car('taxi',STANDS[t.st].node);c.t=t;c.state='idle';TAXIS.push(c);
 const tag=document.createElement('div');tag.className='tag t';tag.textContent=t.p;document.body.appendChild(tag);c.tag=tag;return c}
const free=c=>c.state==='idle'||c.state==='back';

/* ================= ÇAĞRILAR ================= */
let nextCall=6,callId=0;
function makeCall(){const from=Math.random()<.5?wPOI().node:pick(homes);let to,tr=0;do{to=Math.random()<.6?wPOI().node:pick(homes);tr++}while((to===from||Math.hypot(G.nodes[to].x-G.nodes[from].x,G.nodes[to].z-G.nodes[from].z)<700)&&tr<30);
 const p=route(from,to);if(!p)return null;const km=plen(p)/1000;return {id:++callId,from,to,km,fare:Math.round(OPEN+PERKM*km),who:pick(PAX),fromN:placeName(from),toN:placeName(to),age:0,pat:rnd(240,360),taxi:null}}
function stepCalls(dt){nextCall-=dt;
 if(nextCall<=0){const c=makeCall();if(c){QUEUE.push(c);ring();if(!CALL)showCall()}nextCall=rnd(45,80)/(.55+.45*TAXIS.length)}
 for(let i=QUEUE.length-1;i>=0;i--){const c=QUEUE[i];c.age+=dt;if(c.age>c.pat){QUEUE.splice(i,1);note(c.who+' beklemekten vazgeçti');if(CALL===c)CALL=null;showCall()}}
}
function showCall(){if(!CALL)CALL=QUEUE[0]||null;drawCard(true)}
function send(){if(!CALL)return;const fr=TAXIS.filter(free);if(!fr.length)return;const n=G.nodes[CALL.from];
 fr.sort((a,b)=>Math.hypot(a.x-n.x,a.z-n.z)-Math.hypot(b.x-n.x,b.z-n.z));const c=fr[0];
 c.call=CALL;CALL.taxi=c;QUEUE.splice(QUEUE.indexOf(CALL),1);c.state='pick';if(!c.go(CALL.from)){c.path=null;arrive(c)}
 placeMarker('p',CALL.from,CALL.who);showPax(CALL.from);CALL=null;setFollow(c);showCall();tone([660,990])}
function arrive(c){
 if(c.state==='pick'){c.wait=4;c.state='board';clearMarker('p');if(PAXM)PAXM.p.play('walk');setTimeout(hidePax,1600);note(c.call.who+' taksiye bindi');return}
 if(c.state==='ride'){const k=c.call;c.wait=3;c.state='drop';clearMarker('d');S.money+=k.fare;S.trips++;c.t.trips++;save();moneyPop(c,k.fare);tone([1318,1760]);c.call=null;return}
 if(c.state==='back'){c.state='idle'}}
function stepTaxis(dt){for(const c of TAXIS){const wasWait=c.wait>0;const arr=c.step(dt);if(arr)arrive(c);
 if(wasWait&&c.wait<=0){if(c.state==='board'){c.state='ride';c.go(c.call.to);placeMarker('d',c.call.to,c.call.toN)}else if(c.state==='drop'){c.state='back';if(!c.go(STANDS[c.t.st].node))c.state='idle'}}}}

/* ================= TRAFİK ================= */
function spawnTraffic(n){const kinds=['sedan','sedan','van','suv','hatchback-sports','delivery','sedan','suv'];for(let i=0;i<n;i++){const c=new Car(pick(kinds),pick(cityNodes));c.go(pick(cityNodes));
  /* başlangıçta yola dağıt */if(c.path){const k=Math.floor(Math.random()*c.path.length*.6);c.pi=Math.min(k,c.path.length-2);c.node=c.path[c.pi];const n2=G.nodes[c.node];c.x=n2.x;c.z=n2.z}TRAFFIC.push(c)}}
function stepTraffic(dt){for(const c of TRAFFIC){if(c.step(dt)||(!c.path&&c.wait<=0)){c.wait=rnd(1,6);c.go(pick(cityNodes))}}}

/* ================= İŞARETLER ================= */
const MK={};
function placeMarker(k,node,label){clearMarker(k);const n=G.nodes[node],col=k==='p'?0x14161c:0xffc72c;const g=new THREE.Group();
 const beam=new THREE.Mesh(new THREE.CylinderGeometry(2.2,2.2,60,24,1,true),new THREE.MeshBasicMaterial({color:k==='p'?0xffffff:0xffc72c,transparent:true,opacity:.22,depthWrite:false,side:THREE.DoubleSide,blending:THREE.AdditiveBlending}));beam.position.y=30;g.add(beam);
 const ring=new THREE.Mesh(new THREE.RingGeometry(3,4,40),new THREE.MeshBasicMaterial({color:col,transparent:true,opacity:.9,depthWrite:false}));ring.rotation.x=-Math.PI/2;ring.position.y=.3;g.add(ring);
 g.position.set(n.x,0,n.z);scene.add(g);const tag=document.createElement('div');tag.className='tag'+(k==='d'?' d':'');tag.textContent=label;document.body.appendChild(tag);MK[k]={g,ring,tag,x:n.x,z:n.z}}
function clearMarker(k){const m=MK[k];if(!m)return;scene.remove(m.g);m.tag.remove();delete MK[k]}

/* ================= KAMERA ================= */
const tgt=new THREE.Vector3();
function setFollow(c){follow=c;camMode='follow';$('#camIc').innerHTML='<path d="M3 7l6-3 6 3 6-3v13l-6 3-6-3-6 3z"/><path d="M9 4v13M15 7v13"/>';drawCard(true)}
function overview(){camMode='city';follow=null;flyTo(CEN.x,CEN.z,1500,.95);$('#camIc').innerHTML='<circle cx="12" cy="12" r="3"/><path d="M12 2v4M12 18v4M2 12h4M18 12h4"/>';drawCard(true)}
let fly=null;function flyTo(x,z,dist,polar){const off=camera.position.clone().sub(controls.target);const cur=off.length();fly={t:0,from:controls.target.clone(),to:new THREE.Vector3(x,0,z),d0:cur,d1:dist,p0:controls.getPolarAngle(),p1:polar??controls.getPolarAngle(),az:controls.getAzimuthalAngle()}}
$('#camBtn').onclick=()=>{unlock();if(camMode==='follow')overview();else setFollow(follow||TAXIS.find(c=>!free(c))||TAXIS[0])};
renderer.domElement.addEventListener('pointerdown',e=>{downP={x:e.clientX,y:e.clientY,t:performance.now()};fly=null});
let downP=null;renderer.domElement.addEventListener('pointerup',e=>{if(!downP)return;const d=Math.hypot(e.clientX-downP.x,e.clientY-downP.y);if(d<6&&performance.now()-downP.t<400)tapAt(e.clientX,e.clientY);downP=null});
const ray=new THREE.Raycaster();function tapAt(x,y){unlock();const v=new THREE.Vector2(x/innerWidth*2-1,-(y/innerHeight)*2+1);ray.setFromCamera(v,camera);
 let best=null,bd=1e9;for(const c of TAXIS){const p=new THREE.Vector3(c.x,1.2,c.z).project(camera);const sx=(p.x+1)/2*innerWidth,sy=(1-p.y)/2*innerHeight,d=Math.hypot(sx-x,sy-y);if(d<46&&d<bd){bd=d;best=c}}if(best)setFollow(best)}

/* ================= ARAYÜZ ================= */
const ST={idle:['Durakta','#1fa463'],back:['Durağa dönüyor','#8b90a0'],pick:['Yolcuya gidiyor','#f59f00'],board:['Yolcu biniyor','#f59f00'],ride:['Yolcu taşıyor','#3b82f6'],drop:['Yolcu iniyor','#3b82f6']};
const SEND='<svg viewBox="0 0 24 24"><path d="M22 2 11 13M22 2l-7 20-4-9-9-4z"/></svg>';
let lastCard='';
function drawCard(force){const cost=taxiCost(S.taxis.length);
 let f=TAXIS.map((c,i)=>`<button class="chip ${c===follow&&camMode==='follow'?'on':''}" data-i="${i}"><i style="background:${ST[c.state][1]}"></i>${c.t.p}</button>`).join('');
 if(S.money>=cost&&S.taxis.length<12)f+=`<button class="chip add" data-buy="1">+ Taksi al · ${fmt(cost)}</button>`;
 let m='';
 if(CALL){const nfree=TAXIS.filter(free).length,left=Math.max(0,1-CALL.age/CALL.pat);
  m=`<div class="k">YENİ ÇAĞRI${QUEUE.length>1?` · ${QUEUE.length-1} kişi daha bekliyor`:''}</div><h3>${CALL.who}</h3>
  <div class="rt"><div class="a"></div><span>${CALL.fromN}</span><div class="l"></div><div></div><div class="b"></div><span>${CALL.toN}</span></div>
  <div class="meta"><div>Mesafe<b class="num">${CALL.km.toFixed(1).replace('.',',')} km</b></div><div>Ücret<b class="num">${fmt(CALL.fare)}</b></div><div>Sabrı<b class="num">${Math.ceil(CALL.pat-CALL.age>60?(CALL.pat-CALL.age)/60:1)} dk</b></div></div>
  <div class="wait"><i style="width:${left*100}%;background:${left>.5?'#1fa463':left>.25?'#f59f00':'#e5484d'}"></i></div>
  <button class="go" id="goBtn" ${nfree?'':'disabled'}>${SEND}${nfree?'Taksi gönder':'Boş taksi yok, bekle'}</button>`}
 else if(follow&&camMode==='follow'&&!free(follow)){const c=follow,k=c.call;const pr=c.path&&c.total?clamp(c.done/c.total,0,1):1;const remM=c.path?Math.max(0,c.total-c.done):0,min=Math.max(1,Math.round(remM/((c.speed>3?c.speed:8))/60));
  m=`<div class="idle"><div class="pulse" style="background:${ST[c.state][1]}"></div><div style="flex:1;min-width:0"><b>${c.t.d} · ${ST[c.state][0]}</b><span>${k?(c.state==='pick'||c.state==='board'?k.who+' · '+k.fromN:k.toN):'Durak: '+STANDS[c.t.st].n}${c.path?' · '+min+' dk':''}</span><div class="prog"><i style="width:${pr*100}%"></i></div></div></div>`}
 else{const busy=TAXIS.filter(c=>!free(c)).length;m=`<div class="idle"><div class="pulse"></div><div><b>Telefon bekleniyor</b><span>${TAXIS.length} taksi · ${busy} tanesi yolda · bugüne kadar ${S.trips} sefer</span></div></div>`}
 const html=f+'|'+m;if(!force&&html===lastCard)return;lastCard=html;$('#fleet').innerHTML=f;$('#main').innerHTML=m;
 const gb=$('#goBtn');if(gb)gb.onclick=()=>{unlock();send()};
 document.querySelectorAll('#fleet .chip').forEach(b=>b.onclick=()=>{unlock();if(b.dataset.buy){buy();return}const c=TAXIS[+b.dataset.i];setFollow(c)})}
function buy(){const cost=taxiCost(S.taxis.length);if(S.money<cost)return;S.money-=cost;const t=newT(S.taxis.length);S.taxis.push(t);save();const c=spawnTaxi(t);setFollow(c);note('Filoya katıldı: '+t.p+' · şoför '+t.d);tone([523,659,784])}
let noteT=0;function note(t){const n=$('#note');n.textContent=t;n.classList.add('on');clearTimeout(noteT);noteT=setTimeout(()=>n.classList.remove('on'),2600)}
function moneyPop(c,v){const el=document.createElement('div');el.className='money';el.textContent='+'+fmt(v);document.body.appendChild(el);el._c=c;POPS.push(el);setTimeout(()=>{el.remove();POPS.splice(POPS.indexOf(el),1)},2200)}
const POPS=[];
const v3=new THREE.Vector3();function toScreen(x,y,z){v3.set(x,y,z).project(camera);return [(v3.x+1)/2*innerWidth,(1-v3.y)/2*innerHeight,v3.z<1]}
function placeTags(){for(const k in MK){const m=MK[k];const [x,y,ok]=toScreen(m.x,8,m.z);m.tag.style.display=ok?'':'none';m.tag.style.left=x+'px';m.tag.style.top=y+'px'}
 const dCam=camera.position.distanceTo(controls.target);
 for(const c of TAXIS){const [x,y,ok]=toScreen(c.x,3.2,c.z);const show=ok&&(dCam>220||c===follow);c.tag.style.display=show?'':'none';if(show){c.tag.style.left=x+'px';c.tag.style.top=(y-4)+'px'}}
 for(const el of POPS){const [x,y]=toScreen(el._c.x,4,el._c.z);el.style.left=x+'px';el.style.top=y+'px'}}

/* ================= SES ================= */
let AC=null;function unlock(){if(!AC){try{AC=new (window.AudioContext||window.webkitAudioContext)()}catch(e){}}if(AC&&AC.state==='suspended')AC.resume()}
function tone(fs){if(!AC)return;fs.forEach((f,i)=>{const t=AC.currentTime+i*.09,o=AC.createOscillator(),g=AC.createGain();o.type='triangle';o.frequency.value=f;g.gain.setValueAtTime(0,t);g.gain.linearRampToValueAtTime(.06,t+.01);g.gain.exponentialRampToValueAtTime(.0001,t+.18);o.connect(g).connect(AC.destination);o.start(t);o.stop(t+.2)})}
function ring(){tone([880,1175]);setTimeout(()=>tone([880,1175]),420)}

/* ================= GÜNEŞ / SAAT ================= */
function hourNow(){if(Q.get('saat'))return +Q.get('saat');const d=new Date();return d.getHours()+d.getMinutes()/60}
const C1=new THREE.Color(),C2=new THREE.Color();
function lightFor(h){/* 0 gece .. 1 gündüz */const day=h<5||h>21?0:h<7.5?(h-5)/2.5:h>18.5?(21-h)/2.5:1;
 const sunA=((h-6)/12)*Math.PI;sun.intensity=.2+2.3*day;hemi.intensity=.6+.55*day;
 C1.set(0x1d2650);C2.set(0xcfe0ec);const sky=C1.clone().lerp(C2,day);if(day>0&&day<1){sky.lerp(new THREE.Color(0xf0a878),.35*Math.sin(day*Math.PI))}
 scene.background.copy(sky);scene.fog.color.copy(sky);hemi.color.set(day>.5?0xf3f0ff:0x8a96c8);sun.color.set(day>.6?0xffecd2:0xffb27a);
 if(WINMAT)WINMAT.emissiveIntensity=(1-day)*1.15;renderer.toneMappingExposure=.95+.05*day;
 const lv=day<.35;for(const c of TAXIS)c.v.lights.visible=lv;for(const c of TRAFFIC)c.v.lights.visible=lv;
 return {day,sunA:Math.max(.25,Math.min(Math.PI-.25,sunA))}}
let LT={day:1,sunA:1};

/* ================= DÖNGÜ ================= */
let last=performance.now(),uiT=0,lightT=99;
function loop(now){const dt=Math.min(.05,(now-last)/1000);last=now;
 stepCalls(dt);stepTaxis(dt);stepTraffic(dt);for(const w of PEOPLE.walkers)w.step(dt);if(PAXM){PAXM.p.mixer.update(dt);const c=TAXIS.find(k=>k.state==='board');if(c&&PAXM.p.act.getClip().name==='walk'){const dx=c.x-PAXM.p.g.position.x,dz=c.z-PAXM.p.g.position.z;PAXM.p.g.rotation.y=Math.atan2(dx,dz);PAXM.p.g.position.x+=dx*dt*.9;PAXM.p.g.position.z+=dz*dt*.9}}
 /* kamera */
 if(fly){fly.t=Math.min(1,fly.t+dt/1.1);const e=1-Math.pow(1-fly.t,3);controls.target.lerpVectors(fly.from,fly.to,e);const d=fly.d0+(fly.d1-fly.d0)*e,p=fly.p0+(fly.p1-fly.p0)*e;
  camera.position.set(controls.target.x+d*Math.sin(p)*Math.sin(fly.az),d*Math.cos(p),controls.target.z+d*Math.sin(p)*Math.cos(fly.az));if(fly.t>=1)fly=null}
 else if(camMode==='follow'&&follow){tgt.set(follow.x,1.5,follow.z);const dl=tgt.clone().sub(controls.target);const k=1-Math.exp(-dt*5);controls.target.addScaledVector(dl,k);camera.position.addScaledVector(dl,k);
  const d=camera.position.distanceTo(controls.target);if(d>260&&!fly){fly={t:0,from:controls.target.clone(),to:tgt.clone(),d0:d,d1:55,p0:controls.getPolarAngle(),p1:1.05,az:controls.getAzimuthalAngle()}}}
 controls.enablePan=camMode!=='follow';controls.update();
 /* gölge kamerası hedefi takip etsin */
 lightT+=dt;if(lightT>2){lightT=0;LT=lightFor(hourNow());const t=new Date();{const hh=hourNow();$('#time').textContent=String(Math.floor(hh)).padStart(2,'0')+':'+String(Math.floor(hh%1*60)).padStart(2,'0')}const h=hourNow();$('#dayp').textContent=h<6?'Gece':h<11?'Sabah':h<17?'Öğlen':h<21?'Akşam':'Gece'}
 const T=controls.target;sun.position.set(T.x-Math.cos(LT.sunA)*260,Math.sin(LT.sunA)*320+60,T.z+180);sun.target.position.copy(T);
 const dcam=camera.position.distanceTo(T);const sz=clamp(dcam*1.4,90,700);if(Math.abs(sc.right-sz)>20){sc.left=-sz;sc.right=sz;sc.top=sz;sc.bottom=-sz;sc.updateProjectionMatrix()}
 /* işaret halkaları nabız */
 for(const k in MK){const m=MK[k];const s=1+.25*Math.sin(now/260);m.ring.scale.set(s,s,s)}
 tilt(dcam);composer.render();placeTags();
 uiT+=dt;if(uiT>.5){uiT=0;$('#money').textContent=fmt(S.money);drawCard()}
 requestAnimationFrame(loop)}
addEventListener('resize',()=>{camera.aspect=innerWidth/innerHeight;camera.updateProjectionMatrix();renderer.setSize(innerWidth,innerHeight);composer.setSize(innerWidth,innerHeight)});
addEventListener('pagehide',save);

/* ================= BAŞLAT ================= */
(async()=>{
 setLoad(.05,'Şehir kuruluyor');await frame();
 const mp=loadModels();
 await buildCity();
 await mp;setLoad(.88,'Ağaçlar dikiliyor');await frame();await plantTrees();setLoad(.94,'Malkaralılar sokağa çıkıyor');await loadPeople();await frame();spawnWalkers(MOB?24:45);
 for(const t of S.taxis)spawnTaxi(t);spawnTraffic(MOB?22:34);
 LT=lightFor(hourNow());
 const st=G.nodes[STANDS[0].node];controls.target.set(st.x,1.5,st.z);camera.position.set(st.x-40,38,st.z+55);follow=TAXIS[0];
 setLoad(1,'Hazır');drawCard(true);$('#money').textContent=fmt(S.money);
 requestAnimationFrame(t=>{last=t;requestAnimationFrame(loop)});
 if(Q.has('test')){$('#load').classList.add('off');return}
 $('#how').style.display='block';$('#startBtn').style.display='inline-block';$('#lbar').parentElement.style.display='none';$('#lmsg').textContent=S.trips?`Tekrar hoş geldin. ${S.trips} sefer, kasada ${fmt(S.money)}.`:'Durağın müdürü sensin.';
 $('#startBtn').onclick=()=>{unlock();$('#load').classList.add('off');S.seen=true;save();nextCall=4}
})();
window.__G={S,TAXIS,TRAFFIC,QUEUE,send,makeCall,showCall,setFollow,overview,controls,camera,get CALL(){return CALL}};
