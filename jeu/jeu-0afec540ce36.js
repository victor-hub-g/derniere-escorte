window.PARTIES=[["jeu/98db5f3361da.bin",20971520],["jeu/72b4b4af3812.bin",20971520],["jeu/52b0d990e1b6.bin",20971520],["jeu/15b873c4cad2.bin",20971520],["jeu/723db23db127.bin",20971520],["jeu/35df4dd73562.bin",20971520],["jeu/4dfa9476a7b1.bin",20971520],["jeu/a6ca23328956.bin",20971520],["jeu/654a5d58ef2e.bin",20971520],["jeu/80350267812d.bin",20971520],["jeu/d3ffaa2f5ee7.bin",15947044]];
// Telecharge les morceaux du paquet, quatre a la fois, et les garde dans le navigateur pour les parties suivantes
async function telecharger(avance){
  const L=window.PARTIES,tot=L.reduce((a,p)=>a+p[1],0),r=new Uint8Array(tot),mo=v=>Math.round(v/1048576),T=document.getElementById('chargeT');
  let C=null;try{C=await caches.open('derniere-escorte')}catch{}
  const la=new Set();if(C)try{const v=new Set(L.map(p=>new URL(p[0],location.href).href));for(const q of await C.keys())if(v.has(q.url))la.add(q.url);else await C.delete(q)}catch{}
  const reste=L.reduce((a,p)=>a+(la.has(new URL(p[0],location.href).href)?0:p[1]),0);
  if(reste&&(matchMedia('(hover:none) and (pointer:coarse)').matches||navigator.connection?.saveData))await new Promise(ok=>{T.textContent='Ce jeu se joue sur un ordinateur, avec souris et clavier. Il pèse '+mo(tot)+' Mo. ';const b=document.createElement('button');b.textContent='Télécharger quand même';b.style.pointerEvents='auto';b.onclick=ok;T.append(b)});
  let fait=0,k=0;const dire=()=>{avance(fait/tot);T.textContent=reste?'Téléchargement : '+mo(fait)+' Mo sur '+mo(tot):'Lecture'};dire();
  const un=async(p,o)=>{for(let e=0;;e++){let c=0;try{
      let q=C&&e===0?await C.match(p[0]).catch(()=>null):null;const neuf=!q;if(neuf){q=await fetch(p[0],e?{cache:'reload'}:{});if(!q.ok)throw Error(q.status)}
      const f=q.body.getReader();for(;;){const {done,value}=await f.read();if(done)break;if(c+value.length>p[1])throw Error('taille');r.set(value,o+c);c+=value.length;fait+=value.length;dire()}
      if(c!==p[1])throw Error('taille');
      if(neuf&&C)await C.put(p[0],new Response(r.slice(o,o+c))).catch(()=>{});return
    }catch(x){fait-=c;if(e>=4)throw Error('telechargement, '+(x.message||x));await new Promise(s=>setTimeout(s,800*2**e))}}};
  let o=0;const F=L.map(p=>{const a=[p,o];o+=p[1];return a});
  await Promise.all([0,1,2,3].map(async()=>{while(k<F.length){const [p,d]=F[k++];await un(p,d)}}));
  return r;
}
(()=>{'use strict';
// ===== 00-socle.js
// Outils communs, hasard reproductible, bruit, commandes clavier et souris.
const DEV={},T=THREE,V3=T.Vector3,{PI,sin,cos,abs,min,max,sqrt,floor,ceil,exp,atan2,hypot,pow,round,sign,random,tanh}=Math,TAU=PI*2;
const lim=(v,a,b)=>v<a?a:v>b?b:v,doux=t=>{t=lim(t,0,1);return t*t*(3-2*t)},mix=(a,b,t)=>a+(b-a)*t,vers=(k,dt)=>1-exp(-k*dt),rampe=(x,a,b)=>doux((x-a)/(b-a));
const hasard=(a=1,b)=>b===undefined?random()*a:a+random()*(b-a),choix=L=>L[floor(random()*L.length)],angle=a=>atan2(sin(a),cos(a)),autour0=r=>hasard(-r,r);
// Rappels au temps du jeu : ils s'arretent en pause et disparaissent quand la partie recommence
const RAPPELS=[],apres=(t,f)=>RAPPELS.push([t,f]),rappeler=dt=>{for(let i=RAPPELS.length-1;i>=0;i--){const r=RAPPELS[i];if((r[0]-=dt)<=0){RAPPELS.splice(i,1);r[1]()}}};
const $=i=>document.getElementById(i),nf=new Intl.NumberFormat('fr-FR'),nb=v=>nf.format(round(v)),pause=ms=>new Promise(r=>setTimeout(r,ms));
class Alea{constructor(g){this.g=g>>>0||1}n(){let t=this.g+=0x6D2B79F5;t=Math.imul(t^t>>>15,t|1);t^=t+Math.imul(t^t>>>7,t|61);return ((t^t>>>14)>>>0)/4294967296}e(a,b){return a+(b-a)*this.n()}c(L){return L[floor(this.n()*L.length)]}}
const PERM=new Uint8Array(512),GRX=new Float32Array(256),GRY=new Float32Array(256);
{const r=new Alea(17),p=Array.from({length:256},(_,i)=>i);for(let i=255;i>0;i--){const j=floor(r.n()*(i+1));[p[i],p[j]]=[p[j],p[i]]}for(let i=0;i<512;i++)PERM[i]=p[i&255];for(let i=0;i<256;i++){const a=r.n()*TAU;GRX[i]=cos(a);GRY[i]=sin(a)}}
function gn(x,y){
  const i=floor(x),j=floor(y),u=x-i,v=y-j,a=i&255,b=j&255,q=u*u*u*(u*(u*6-15)+10),r=v*v*v*(v*(v*6-15)+10);
  const h=PERM[a+PERM[b]],k=PERM[(a+1&255)+PERM[b]],l=PERM[a+PERM[b+1&255]],m=PERM[(a+1&255)+PERM[b+1&255]];
  const n0=GRX[h]*u+GRY[h]*v,n1=GRX[k]*(u-1)+GRY[k]*v,n2=GRX[l]*u+GRY[l]*(v-1),n3=GRX[m]*(u-1)+GRY[m]*(v-1);
  return (n0+(n1-n0)*q+(n2+(n3-n2)*q-n0-(n1-n0)*q)*r)*1.5;
}
const EUL=new T.Euler(),T1=new V3(),T2=new V3(),T3=new V3(),T4=new V3(),T5=new V3(),T6=new V3(),T7=new V3(),HAUT=new V3(0,1,0),AXX=new V3(1,0,0),AXZ=new V3(0,0,1);
const QA=new T.Quaternion(),QB=new T.Quaternion(),QC=new T.Quaternion(),QD=new T.Quaternion();

// ---------- Entrees
const touches=new Set(),souris={dx:0,dy:0,g:false,d:false,molette:0},appuis=[];
let capture=false;
addEventListener('keydown',e=>{if(/^(INPUT|TEXTAREA)$/.test(e.target.tagName))return;if(['Space','Tab','ArrowUp','ArrowDown'].includes(e.code)||e.code==='KeyS'&&e.ctrlKey)e.preventDefault();if(!e.repeat)appuis.push(e.code);touches.add(e.code)});
addEventListener('keyup',e=>{touches.delete(e.code);appuis.push('-'+e.code)});
addEventListener('blur',()=>{touches.clear();souris.g=souris.d=false});
addEventListener('mousemove',e=>{if(!capture)return;souris.dx+=lim(e.movementX,-300,300);souris.dy+=lim(e.movementY,-300,300)});
addEventListener('mousedown',e=>{if(!capture)return;if(e.button===0){souris.g=true;appuis.push('Tir')}if(e.button===2){souris.d=true;appuis.push('Vise')}if(e.button===1||e.button===3||e.button===4){touches.add('Milieu');appuis.push('Milieu');e.preventDefault()}});
addEventListener('mouseup',e=>{if(e.button===0)souris.g=false;if(e.button===2)souris.d=false;if(e.button===1||e.button===3||e.button===4){touches.delete('Milieu');appuis.push('-Milieu');if(capture)e.preventDefault()}});
addEventListener('wheel',e=>{if(capture)souris.molette+=sign(e.deltaY)},{passive:true});
addEventListener('contextmenu',e=>e.preventDefault());
const appuye=(...c)=>c.some(k=>touches.has(k)),appuyeA=c=>appuis.includes(c);

// ===== 05-paquet.js
// Lecture du paquet : geometries, textures reunies par la carte graphique, carte du col, sons.
const M={},SONS={};
let CARTE=null;
const camPlate=new T.OrthographicCamera(-1,1,1,-1,0,1),ecranG=new T.PlaneGeometry(2,2);
// Une passe plein ecran : un fragment, des uniformes, une cible
class Passe{
  static L=[];
  constructor(frag,u={},o={}){Passe.L.push(this);this.u=u;this.m=new T.ShaderMaterial({uniforms:u,depthTest:false,depthWrite:false,glslVersion:T.GLSL3,vertexShader:'out vec2 vUv;void main(){vUv=uv;gl_Position=vec4(position.xy,0.,1.);}',fragmentShader:'precision highp float;precision highp sampler2D;precision highp sampler2DArray;precision highp sampler2DShadow;in vec2 vUv;layout(location=0) out vec4 S;\n'+frag,...o});this.s=new T.Scene();const e=new T.Mesh(ecranG,this.m);e.frustumCulled=false;this.s.add(e)}
  vers(r,cible){const a=r.getRenderTarget();r.setRenderTarget(cible);r.render(this.s,camPlate);r.setRenderTarget(a)}
}
async function octetsPaquet(avance){
  if(window.PARTIES)return telecharger(avance);if(window.PAQUET){const r=await fetch(window.PAQUET+'?'+Date.now());return new Uint8Array(await r.arrayBuffer())}
  // Chaque bloc est decode directement a sa place, puis rendu a la memoire
  const E=[...document.querySelectorAll('script.paquet')],nE=E.length,T0=E.map(e=>{const t=e.textContent;return t.length/4*3-(t.endsWith('==')?2:t.endsWith('=')?1:0)}),r=new Uint8Array(T0.reduce((a,b)=>a+b,0));let o=0;
  for(let i=0;i<nE;i++){const e=E[i],t=e.textContent;if(r.setFromBase64)r.subarray(o,o+T0[i]).setFromBase64(t);else for(let k=0;k<t.length;k+=1048576){const s=atob(t.substr(k,1048576)),b=o+k/4*3;for(let j=0;j<s.length;j++)r[b+j]=s.charCodeAt(j)}o+=T0[i];e.textContent='';e.remove();E[i]=null;avance?.((i+1)/nE);await pause(0)}
  return r;
}
const degonfler=async b=>new Response(new Blob([b]).stream().pipeThrough(new DecompressionStream('deflate-raw'))).arrayBuffer();
async function lirePaquet(r,avance){
  const o=await octetsPaquet(v=>avance(v*.25,'Lecture')),v=new DataView(o.buffer,o.byteOffset),lj=v.getUint32(0,true),lg=v.getUint32(4,true),lb=v.getUint32(8,true);
  const J=JSON.parse(new TextDecoder().decode(o.subarray(16,16+lj))),G=await degonfler(o.subarray(16+lj,16+lj+lg)),F=o.subarray(16+lj+lg),fichier=([a,n])=>F.subarray(a,a+n);
  if(G.byteLength!==lb)throw Error('Paquet incomplet');
  for(const [nom,m] of Object.entries(J.modeles)){
    for(const l of m.lods){
      const q=new Uint16Array(G,l.p,l.n*4),p=new Float32Array(l.n*3);for(let i=0;i<l.n;i++)for(let k=0;k<3;k++)p[i*3+k]=l.lo[k]+q[i*4+k]/65535*(l.hi[k]-l.lo[k]);
      const A=l.a={position:new T.BufferAttribute(p,3),normal:new T.BufferAttribute(new Int8Array(G,l.nn,l.n*4),4,true),aX:new T.BufferAttribute(new Uint8Array(G,l.x,l.n*4),4,false)};
      if(l.uv!==undefined)A.uvT=new T.BufferAttribute(new Uint16Array(G,l.uv,l.n*2),2,true);
      if(l.c!==undefined){A.couleur=new T.BufferAttribute(new Uint8Array(G,l.c,l.n*4),4,true);A.lueurS=new T.BufferAttribute(new Uint8Array(G,l.e,l.n*4),4,true)}
      if(l.j!==undefined){A.joints=new T.BufferAttribute(new Uint8Array(G,l.j,l.n*4),4,false);A.poidsO=new T.BufferAttribute(new Uint8Array(G,l.w,l.n*4),4,true)}
      l.index=new T.BufferAttribute(l.n>65535?new Uint32Array(G,l.t,l.nt):new Uint16Array(G,l.t,l.nt),1);
    }
    if(m.os){m.os.i={};m.os.noms.forEach((n,i)=>m.os.i[n]=i);m.os.p=m.os.noms.map((_,i)=>new V3(...m.os.tete.slice(i*3,i*3+3)))}
    if(m.points)for(const k in m.points)m.points[k]=new V3(...m.points[k]);
    m.nom=nom;M[nom]=m;m.lods.forEach(l=>l.haut=l.hi[1]);
  }
  // Textures : l'image des couleurs et la mosaique des reliefs sont fondues en deux textures compactes
  // Les reliefs sont gris : un seul canal part vers la carte graphique, et c'est elle qui remet les images a l'endroit
  const bitmap=async(f,nom,gris)=>{let b;try{b=await createImageBitmap(new Blob([fichier(f)],{type:'image/webp'}),{premultiplyAlpha:'none',colorSpaceConversion:'none'})}catch(e){throw Error('image illisible : '+nom+', '+(e.message||e))}const t=new T.Texture(b);t.flipY=false;if(gris){t.format=T.RedFormat;t.internalFormat='R8'}t.generateMipmaps=false;t.minFilter=t.magFilter=T.NearestFilter;t.needsUpdate=true;t.fermer=()=>{t.dispose();b.close()};return t};
  const u={c:{value:null},g:{value:null},a:{value:null},t:{value:0},mode:{value:0},al:{value:0}},pa=new Passe(`uniform sampler2D c,g,a;uniform int t,mode;uniform float al;float p(int k){ivec2 q=ivec2(gl_FragCoord.xy);return texelFetch(g,ivec2(q.x+t*(k%3),textureSize(g,0).y-1-q.y-(k<3?t:0)),0).r;}
    void main(){ivec2 q=ivec2(gl_FragCoord.xy);q.y=textureSize(c,0).y-1-q.y;if(mode==0){float l=p(5);S=vec4(texelFetch(c,q,0).rgb,al>.5?texelFetch(a,q,0).r:l>.045?.5+.5*l:.49*p(4));}else if(mode==1)S=vec4(p(0),p(1),p(2),p(3));else if(mode==2)S=vec4(texelFetch(c,q,0).rgb,p(4));else S=vec4(p(0),p(1),p(2),p(3));}`,u);
  // Essais rapides : ?leger saute les images
  const LEGER=!!DEV.location?.search.includes('leger');if(LEGER){const gris=(a,b,c,d)=>{const t=new T.DataTexture(new Uint8Array([a,b,c,d]),1,1);t.needsUpdate=true;return t},A=gris(150,140,130,0),B=gris(128,128,230,200);for(const m of Object.values(J.modeles))if(m.img.c){m.tA=A;m.tB=B;m.img={}}}
  const L=Object.values(J.modeles).filter(m=>m.img.c),tot=L.length;let fait=0;
  const cible=t=>new T.WebGLRenderTarget(t,t,{depthBuffer:false,generateMipmaps:true,minFilter:T.LinearMipmapLinearFilter,magFilter:T.LinearFilter,anisotropy:8,wrapS:T.RepeatWrapping,wrapT:T.RepeatWrapping});
  // Les images se decodent quelques-unes a l'avance, sur les autres coeurs du processeur
  const file=[],lancer=i=>file[i]??=Promise.all([bitmap(L[i].img.c,L[i].nom),bitmap(L[i].img.g,L[i].nom,1),L[i].img.a?bitmap(L[i].img.a,L[i].nom,1):null]);
  for(let i=0;i<L.length;i++){for(let k=i;k<min(L.length,i+7);k++)lancer(k);
    const m=L[i],[c,g,a]=await file[i],t=c.image.width;file[i]=1;u.c.value=c;u.g.value=g;u.a.value=a;u.al.value=a?1:0;u.t.value=t;
    const A=cible(t),B=cible(t);u.mode.value=0;pa.vers(r,A);u.mode.value=1;pa.vers(r,B);m.tA=A.texture;m.tB=B.texture;m.alpha=!!a;c.fermer();g.fermer();a?.fermer();avance(.25+.6*++fait/tot,'Modèles');
  }
  // La carte : hauteurs en differences sur deux octets, masques sur un octet
  {const b=fichier(J.carte),d=new DataView(b.buffer,b.byteOffset),le=d.getUint32(0,true),lc=d.getUint32(4,true),E=JSON.parse(new TextDecoder().decode(b.subarray(8,8+le))),R=new Uint8Array(await degonfler(b.subarray(8+le,8+le+lc)));let p=0;
   CARTE={Y0:E.Y0,cartes:E.cartes.map(c=>{const n=c.n,q=new Uint16Array(n*n),h=new Float32Array(n*n),D=R.subarray(p,p+n*n*2);p+=n*n*2;for(let j=0;j<n;j++)for(let i=0;i<n;i++){const k=i+j*n,a=i?j?q[k-1]+q[k-n]-q[k-n-1]:q[k-1]:j?q[k-n]:0;q[k]=a+(D[k]|D[k+n*n]<<8);h[k]=c.lo+q[k]/65535*(c.hi-c.lo)}return {...c,h}})};
   const N=1024*1024,plan=k=>R.subarray(p+k*N,p+(k+1)*N),mele=k=>{const r=new Uint8Array(N*4);for(let c=0;c<4;c++){const s=plan(k+c);for(let i=0;i<N;i++)r[i*4+c]=s[i]}return r};CARTE.m1=mele(0);CARTE.m2=mele(4);const Z=E.zones,o=p+8*N,z=CARTE.zones=new Uint8Array(Z*Z*4);CARTE.nz=Z;for(let i=0;i<Z*Z;i++){z[i*4]=R[o+i];z[i*4+1]=R[o+Z*Z+i]}}
  for(const [k,s] of Object.entries(J.sons))SONS[k]={...s,octets:s.f.map(f=>fichier(f).slice().buffer)};
  avance(.88,'Relief');
}

// ===== 10-monde.js
// Le monde vu par la carte graphique : uniformes partages, hauteurs, brume, ombres, et la matiere commune a tout le jeu.
const U={
  temps:{value:0},soleilDir:{value:new V3(0,1,0)},soleilC:{value:new T.Color(1,1,1)},cielC:{value:new T.Color(.4,.5,.6)},
  brumeC:{value:new T.Color(.6,.6,.65)},brumeS:{value:new T.Color(1,.7,.4)},brume:{value:new T.Vector4(.0009,50,30,1e-6)}, // densite basse, altitude, hauteur, densite lointaine
  pluie:{value:0},sab:{value:0},eau:{value:0},nuit:{value:0},vent:{value:new T.Vector2(1,.35)},oeil:{value:new V3()},heros:{value:new V3(0,-999,0)},cerne:{value:0},lampes:{value:Array.from({length:5},()=>new T.Vector4())},tBruit:{value:null},
  tH0:{value:null},tH1:{value:null},tH2:{value:null},tM1:{value:null},tM2:{value:null},tZone:{value:null},tMarq:{value:null},tChaud:{value:null},tSolD:{value:null},
  tO0:{value:null},tO1:{value:null},mO0:{value:new T.Matrix4()},mO1:{value:new T.Matrix4()},tR0:{value:null},tR1:{value:null},ombF:{value:1},
};
const GLSL_BASE=`
uniform vec4 teinte;
precision highp sampler2D;precision highp sampler2DArray;precision highp sampler2DShadow;
uniform float temps,pluie,sab,eau,nuit,ombF,cerne;uniform vec3 soleilDir,soleilC,cielC,brumeC,brumeS,oeil,heros;uniform vec4 brume;uniform vec2 vent;
uniform sampler2D tH0,tH1,tH2,tM1,tM2,tZone,tBruit,tMarq,tChaud,tSolD,tR0,tR1;uniform sampler2DShadow tO0,tO1;uniform mat4 mO0,mO1;
float haut(vec2 p){vec2 q=abs(p);float m=max(q.x,q.y);if(m<255.)return texture(tH0,(p+256.)/512.).r;if(m<1020.)return texture(tH1,(p+1024.)/2048.).r;return texture(tH2,(p+8192.)/16384.).r;}
// Lecture lissee par une spline : pas de facettes dans les courbes
float hautB(vec2 p){vec2 q=abs(p);if(max(q.x,q.y)>253.)return haut(p);vec2 s=(p+256.)*2.-.5,i=floor(s),f=s-i,f2=f*f,f3=f2*f,w0=(1.-3.*f+3.*f2-f3)/6.,w1=(4.-6.*f2+3.*f3)/6.,w3=f3/6.,w2=1.-w0-w1-w3,a=w0+w1,b=w2+w3,u=(i-.5+w1/a)/1024.,v=(i+1.5+w3/b)/1024.;
  return (texture(tH0,vec2(u.x,u.y)).r*a.x+texture(tH0,vec2(v.x,u.y)).r*b.x)*a.y+(texture(tH0,vec2(u.x,v.y)).r*a.x+texture(tH0,vec2(v.x,v.y)).r*b.x)*b.y;}
vec3 normaleSol(vec2 p,float e){return normalize(vec3(haut(p-vec2(e,0.))-haut(p+vec2(e,0.)),2.*e,haut(p-vec2(0.,e))-haut(p+vec2(0.,e))));}
vec3 brumer(vec3 c,vec3 p){
  vec3 r=p-cameraPosition;float d=length(r);r/=max(d,.001);float k=r.y/brume.z;k=abs(k)<1e-4?1e-4:k;
  float h=brume.x*exp(-(cameraPosition.y-brume.y)/brume.z)*(1.-exp(-clamp(d*k,-50.,50.)))/k,f=1.-exp(-max(h,0.)-min(d*d*brume.w,d*brume.w*3000.)),s=max(dot(r,soleilDir),0.);
  return mix(c,brumeC+brumeS*(pow(s,8.)*.55+pow(s,2.)*.12),clamp(f,0.,1.));}
`;
const GLSL_OMBRE=`
float grain(vec2 p){return fract(52.9829189*fract(dot(p,vec2(.06711056,.00583715))));}
float carteO(sampler2DShadow t,vec3 q,float r,float a){float s=0.;float c=cos(a),n=sin(a);mat2 m=mat2(c,n,-n,c);
  const vec2 K[8]=vec2[8](vec2(-.326,-.406),vec2(-.840,-.074),vec2(-.696,.457),vec2(-.203,.621),vec2(.962,-.195),vec2(.473,-.480),vec2(.519,.767),vec2(.185,-.893));
  for(int i=0;i<8;i++)s+=texture(t,vec3(q.xy+m*K[i]*r,q.z));return s*.125;}
// Lumiere du soleil au point P : montagnes, puis cascade lointaine, puis cascade proche
float soleilEn(vec3 P){vec2 q=abs(P.xz);float h,e;if(max(q.x,q.y)<505.){h=texture(tR0,(P.xz+512.)/1024.).r;e=.5;}else{h=texture(tR1,(P.xz+8192.)/16384.).r;e=14.;}return smoothstep(-e,e*2.2,P.y-h);}
float ombrage(vec3 P,vec3 N,vec2 px){
  float s=soleilEn(P);if(s<.01)return 0.;float a=grain(px)*6.2832;
  vec4 q=mO0*vec4(P+N*.035,1.);float b=max(max(abs(q.x-.5),abs(q.y-.5))*2.,q.z>1.?2.:0.);float o=1.;
  if(b<1.)o=carteO(tO0,q.xyz,.0011,a);
  if(b>.86){vec4 w=mO1*vec4(P+N*.12,1.);float c=max(abs(w.x-.5),abs(w.y-.5))*2.,l=c<1.&&w.z<1.?mix(carteO(tO1,w.xyz,.00075,a),1.,smoothstep(.88,1.,c)):1.;o=mix(o,l,smoothstep(.86,.99,b));}
  return s*mix(1.,o,ombF);}
`;
{const c=T.ShaderChunk,k='getDirectionalLightInfo( directionalLight, directLight );';if(!c.lights_fragment_begin.includes(k))console.warn('eclairage non modifie');c.lights_fragment_begin=c.lights_fragment_begin.replace(k,k+'\n#ifdef MONDE\n directLight.color*=ombreSol;\n#endif');}

// Une matiere : vs et fs sont des declarations, vp calcule gP (position) et gN (normale), fm remplit alb, rug, met, lum, ao, NN, trans
const matieresFaites=[];U.teinte={value:new T.Vector4(1,1,1,0)};
// La couleur d'armure du joueur remplace l'orange, partout ou il est peint : armure, armes, allies
const GLSL_TEINTE='if(teinte.w>0.){float q=smoothstep(1.45,2.2,alb.r/max(alb.g,.003))*smoothstep(1.2,2.2,alb.g/max(alb.b,.003))*smoothstep(.035,.12,alb.r);alb=mix(alb,teinte.rgb*dot(alb,vec3(.62,.34,.04))*2.05,q);}\n';
// Lumiere d'appoint de l'armure, seulement quand le joueur est cerne : on lit les carapaces, l'ambiance reste
const GLSL_APPOINT=`// Les lampadaires du camp, la nuit : une flaque de lumiere chaude au pied de chacun, sans ombre portee
uniform vec4 lampes[5];vec3 lampion(vec3 P,vec3 N,vec3 a,float o){vec3 s=vec3(0.);if(nuit<.12)return s;for(int i=0;i<5;i++){vec3 L=lampes[i].xyz-P;float d=dot(L,L);if(lampes[i].w<=0.||d>330.)continue;float f=1.-d/330.;s+=lampes[i].w*f*f*(max(dot(N,L)/sqrt(d),0.)*.9+.1)/(d*.35+1.5);}return a*s*vec3(1.,.64,.32)*nuit*(.5+.5*o);}
vec3 appoint(vec3 P,vec3 N,vec3 V,vec3 a,float r,float m,float o){vec3 L=mix(cameraPosition,heros,.35)+vec3(0.,1.6,0.)-P;float d=length(L);L/=d;float k=cerne*(.50-.17*nuit)/(1.+d*d*.030),n=max(dot(N,L)*.7+.3,0.),s=pow(max(dot(N,normalize(L+V)),0.),mix(70.,9.,r))*(1.-.65*r)*mix(.05,.30,m);return (a*n*1.5+s)*k*(.35+.65*o)*vec3(1.,.95,.88);}`;
function matiere({nom,def={},u={},vs='',vp='',fs='',fm='',double=false,ombre=true,avant='',fin=''}){
  const D={MONDE:1,...def},m=new T.MeshStandardMaterial({side:double?T.DoubleSide:T.FrontSide});m.defines={...m.defines,...D};m.nom=nom;
  const TV=GLSL_BASE+'\nout vec3 vMonde,vNm;vec3 gP,gN;\n'+vs+'\n';
  m.onBeforeCompile=s=>{
    Object.assign(s.uniforms,U,u);
    s.vertexShader=TV+s.vertexShader.replace('#include <beginnormal_vertex>',vp+';vec3 objectNormal=gN;').replace('#include <begin_vertex>','vec3 transformed=gP;vMonde=gP;vNm=gN;');
    s.fragmentShader=GLSL_BASE+GLSL_OMBRE+GLSL_APPOINT+'\nin vec3 vMonde,vNm;\n'+fs+'\n'+s.fragmentShader.replace('void main() {',`void main() {
      float fondu=1.;${avant}
      vec3 alb=vec3(.5),lum=vec3(0.),Ng=normalize(gl_FrontFacing?vNm:-vNm),NN=Ng,V=normalize(cameraPosition-vMonde);float rug=.8,met=0.,ao=1.,trans=0.,F0=.04;
      ${fm}
      {vec3 dn=fwidth(NN);rug=min(1.,sqrt(rug*rug+min(dot(dn,dn)*.55,.22)));}
      float ombreSol=ombrage(vMonde,Ng,gl_FragCoord.xy);`)
    .replace('#include <map_fragment>','diffuseColor.rgb=alb;').replace('#include <roughnessmap_fragment>','float roughnessFactor=rug;').replace('#include <metalnessmap_fragment>','float metalnessFactor=met;')
    .replace('#include <normal_fragment_maps>','normal=normalize((viewMatrix*vec4(NN,0.)).xyz);')
    .replace('#include <lights_physical_fragment>','#include <lights_physical_fragment>\n material.specularColor=mix(vec3(F0),alb,met);')
    .replace('#include <emissivemap_fragment>','totalEmissiveRadiance=lum+lampion(vMonde,NN,alb,ao)+(cerne>.01?appoint(vMonde,NN,V,alb,rug,met,ao):vec3(0.))+trans*alb*(soleilC*ombreSol*(pow(max(dot(-V,soleilDir),0.),4.)*1.6+.28*max(0.,dot(-NN,soleilDir)))+cielC*.10);')
    .replace('#include <aomap_fragment>','reflectedLight.indirectDiffuse*=ao;reflectedLight.indirectSpecular*=mix(ao*ao,1.,.15);reflectedLight.directDiffuse*=.6+.4*ao;reflectedLight.directSpecular*=.5+.5*ao;')
    .replace('#include <fog_fragment>','gl_FragColor.rgb=brumer(min(gl_FragColor.rgb,vec3(mix(26.,5.,nuit))+lum*4.),vMonde);'+fin);
  };
  m.customProgramCacheKey=()=>nom+JSON.stringify(D);
  let pro=null;
  if(ombre){pro=new T.ShaderMaterial({glslVersion:T.GLSL3,side:T.DoubleSide,defines:{...D,OMBRE:1},uniforms:{...U,...u},colorWrite:false,
    vertexShader:TV+'\nvoid main(){'+vp+';vMonde=gP;vNm=gN;gl_Position=projectionMatrix*viewMatrix*vec4(gP,1.);}',
    fragmentShader:'precision highp float;'+GLSL_BASE+'\nin vec3 vMonde,vNm;\n'+(ombre==='decoupe'?fs:'')+'\nvoid main(){'+(ombre==='decoupe'?'DECOUPE':'')+'}'})}
  const r={m,pro};matieresFaites.push(r);return r;
}
// Relief d'une texture de normales sans tangentes : repere deduit des derivees ecran
const GLSL_REL=`vec3 relTan(vec3 N,vec3 P,vec2 uv,vec2 xy){vec3 m=vec3(xy*2.-1.,0.);m.z=sqrt(max(.04,1.-dot(m.xy,m.xy)));vec3 a=dFdx(P),b=dFdy(P);vec2 c=dFdx(uv),d=dFdy(uv);vec3 e=cross(b,N),f=cross(N,a),t=e*c.x+f*d.x,u=e*c.y+f*d.y;float g=max(dot(t,t),dot(u,u)),s=g<=0.?0.:inversesqrt(g);return normalize(t*(m.x*s)+u*(m.y*s)+N*m.z);}`;

// ---------- Ombres : deux cascades dans des textures de profondeur comparees par la carte graphique
class Ombres{
  constructor(r){
    this.r=r;this.scene=new T.Scene();this.c=[[34,3072],[128,3072]].map(([d,n])=>{const t=new T.WebGLRenderTarget(n,n,{depthBuffer:true});t.depthTexture=new T.DepthTexture(n,n,T.UnsignedIntType);t.depthTexture.compareFunction=T.LessEqualCompare;t.depthTexture.minFilter=t.depthTexture.magFilter=T.LinearFilter;const c=new T.OrthographicCamera(-d,d,d,-d,1,520);c.matrixAutoUpdate=false;return {d,n,t,c}});
    U.tO0.value=this.c[0].t.depthTexture;U.tO1.value=this.c[1].t.depthTexture;this.k=0;this.biais=new T.Matrix4().set(.5,0,0,.5,0,.5,0,.5,0,0,.5,.5,0,0,0,1);
    // Altitude a partir de laquelle un point voit le soleil : une carte proche, une carte lointaine
    const f=(a,b)=>new T.WebGLRenderTarget(a,a,{type:T.FloatType,format:T.RedFormat,depthBuffer:false,minFilter:T.LinearFilter,magFilter:T.LinearFilter});this.R=[f(1024),f(512)];
    this.pr=new Passe(GLSL_BASE+`uniform vec2 z;void main(){vec2 p=(vUv-.5)*z.x;vec2 d=soleilDir.xz;float l=max(length(d),1e-4),k=soleilDir.y/l;d/=l;float m=-1e4,t=z.y;for(int i=0;i<88;i++){vec2 q=p+d*t;m=max(m,haut(q)-t*k);t+=z.y*(1.+float(i)*.085);}S=vec4(m,0.,0.,1.);}`,{...U,z:{value:new T.Vector2()}});
  }
  relief(){const z=this.pr.u.z.value;z.set(1024,1.6);this.pr.vers(this.r,this.R[0]);z.set(16384,24);this.pr.vers(this.r,this.R[1]);U.tR0.value=this.R[0].texture;U.tR1.value=this.R[1].texture}
  bande(){if(!(this.rk>=0))return;const i=this.rk,k=i<12?0:1,N=k?4:12,j=k?i-12:i,c=this.R[k],h=ceil(c.height/N),z=this.pr.u.z.value;if(k)z.set(16384,24);else z.set(1024,1.6);c.scissorTest=true;c.scissor.set(0,j*h,c.width,h);this.pr.vers(this.r,c);c.scissorTest=false;c.scissor.set(0,0,c.width,c.height);if(++this.rk>=16)this.rk=-1}
  // Cadre chaque cascade devant la camera, par pas d'un pixel d'ombre pour que rien ne scintille
  cadrer(cam){
    const d=U.soleilDir.value,f=T1.set(0,0,-1).applyQuaternion(cam.quaternion).setY(0).normalize();
    for(const c of this.c){const o=c.c,av=c.d*.62;T2.copy(cam.position).addScaledVector(f,av);const e=T3.crossVectors(HAUT,d).normalize(),g=T4.crossVectors(d,e),t=2*c.d/c.n,a=round(T2.dot(e)/t)*t,b=round(T2.dot(g)/t)*t,k=T2.dot(d);
      T5.set(0,0,0).addScaledVector(e,a).addScaledVector(g,b).addScaledVector(d,k+260);const m=o.matrix.elements;m[0]=e.x;m[1]=e.y;m[2]=e.z;m[3]=0;m[4]=g.x;m[5]=g.y;m[6]=g.z;m[7]=0;m[8]=d.x;m[9]=d.y;m[10]=d.z;m[11]=0;m[12]=T5.x;m[13]=T5.y;m[14]=T5.z;m[15]=1;
      o.matrixWorld.copy(o.matrix);o.matrixWorldInverse.copy(o.matrix).invert();c.M=(c.M||new T.Matrix4()).multiplyMatrices(this.biais,o.projectionMatrix).multiply(o.matrixWorldInverse);c.x=T2.x;c.z=T2.z}
  }
  rendre(){
    const r=this.r,a=r.getRenderTarget();this.k++;
    for(let i=0;i<2;i++){if(i===1&&this.k%2&&this.k>4)continue;const c=this.c[i];for(const o of this.scene.children)o.visible=o.actif!==false&&(o.cascades===undefined||(o.cascades>>i&1)===1);r.setRenderTarget(c.t);r.clear(false,true,false);r.render(this.scene,c.c);(i?U.mO1:U.mO0).value.copy(c.M)}
    r.setRenderTarget(a);
  }
}

// ===== 15-terrain.js
// Le terrain : hauteurs modifiables, surface praticable, maillage emboite autour de la camera, marques au sol.
// H : le sol. HC : l'epaisseur des mortes. HS : ce sur quoi on marche (sol, murs, toits, epaves, et les mortes par-dessus). Grille de 0,5 m sur 512 m, centree sur le fort.
const MN=1024,MP=.5,MX=-256,H=new Float32Array(MN*MN),H0=new Float32Array(MN*MN),HS=new Float32Array(MN*MN),HC=new Float32Array(MN*MN),SOLD=new Uint8Array(MN*MN*4),MEUBLE=new Uint8Array(MN*MN); // MEUBLE : 1 le sable coule, 2 fosse
let CM=null,CL=null,Y0=50;
const lire2=(c,x,z)=>{const n=c.n;let u=lim((x-c.x0)/c.pas-.5,0,n-1.001),v=lim((z-c.x0)/c.pas-.5,0,n-1.001);const i=u|0,j=v|0,k=i+j*n,h=c.h;u-=i;v-=j;return (h[k]*(1-u)+h[k+1]*u)*(1-v)+(h[k+n]*(1-u)+h[k+n+1]*u)*v};
function lireG(A,x,z){let u=(x-MX)*2-.5,v=(z-MX)*2-.5;const i=u|0,j=v|0,k=i+j*MN;u-=i;v-=j;return (A[k]*(1-u)+A[k+1]*u)*(1-v)+(A[k+MN]*(1-u)+A[k+MN+1]*u)*v}
const dedans=(x,z)=>x>-255&&x<255&&z>-255&&z<255;
const sol=(x,z)=>dedans(x,z)?lireG(H,x,z):max(abs(x),abs(z))<1020?lire2(CM,x,z):lire2(CL,x,z);
const praticable=(x,z)=>dedans(x,z)?lireG(HS,x,z):sol(x,z);
const icm=(x,z)=>lim(floor((x-MX)*2),0,MN-1)+MN*lim(floor((z-MX)*2),0,MN-1);
function normaleDe(A,x,z,o,e=.6){if(!dedans(x-e,z-e)||!dedans(x+e,z+e))return o.set(0,1,0);return o.set(lireG(A,x-e,z)-lireG(A,x+e,z),2*e,lireG(A,x,z-e)-lireG(A,x,z+e)).normalize()}
// Rencontre d'un rayon avec le sol nu
function rayonSol(a,d,mx=600){let t=0,p=0;for(let k=0;k<260&&t<mx;k++){const y=a.y+d.y*t-sol(a.x+d.x*t,a.z+d.z*t);if(y<0){let l=p,h=t;for(let q=0;q<12;q++){const m=(l+h)/2;if(a.y+d.y*m<sol(a.x+d.x*m,a.z+d.z*m))h=m;else l=m}return h}p=t;t+=max(.18,y*.5,t*.0045)}return mx}

const GLSL_BRUIT=`
vec2 h2(vec2 p){p=vec2(dot(p,vec2(127.1,311.7)),dot(p,vec2(269.5,183.3)));return fract(sin(p)*43758.5453);}
float gp(vec2 p,float n){vec2 i=floor(p),f=fract(p),u=f*f*f*(f*(f*6.-15.)+10.);vec2 a=normalize(h2(mod(i,n))-.5+1e-4),b=normalize(h2(mod(i+vec2(1,0),n))-.5+1e-4),c=normalize(h2(mod(i+vec2(0,1),n))-.5+1e-4),d=normalize(h2(mod(i+1.,n))-.5+1e-4);
  return mix(mix(dot(a,f),dot(b,f-vec2(1,0)),u.x),mix(dot(c,f-vec2(0,1)),dot(d,f-1.),u.x),u.y)*1.5;}
float fb(vec2 p,float n,int o){float s=0.,a=.5;for(int i=0;i<o;i++){s+=a*gp(p,n);p*=2.;n*=2.;p+=mod(vec2(7.,13.),n);a*=.5;}return s;}
vec4 vo(vec2 p,float n){vec2 i=floor(p),f=fract(p);float a=9.,b=9.;vec2 id=vec2(0.);for(int y=-1;y<=1;y++)for(int x=-1;x<=1;x++){vec2 g=vec2(x,y),o=h2(mod(i+g,n)),r=g+o-f;float d=dot(r,r);if(d<a){b=a;a=d;id=mod(i+g,n);}else if(d<b)b=d;}return vec4(sqrt(a),sqrt(b),h2(id+7.));}`;
function texBruit(r,t,corps,o={}){const c=new T.WebGLRenderTarget(t,t,{depthBuffer:false,generateMipmaps:true,minFilter:T.LinearMipmapLinearFilter,magFilter:T.LinearFilter,wrapS:T.RepeatWrapping,wrapT:T.RepeatWrapping,anisotropy:4,...o});new Passe(GLSL_BRUIT+`void main(){${corps}}`).vers(r,c);return c.texture}

// Demi-largeur d'un anneau du maillage, en mailles : 96 garde les parois du defile a deux metres pres depuis le camp
const MAILLE=96;
class Terrain{
  constructor(scene,ombres,r){
    this.r=r;const [f,m,l]=CARTE.cartes;H0.set(f.h);H.set(f.h);HS.set(f.h);CM=m;CL=l;Y0=CARTE.Y0;
    const ht=(d,n)=>{const t=new T.DataTexture(d,n,n,T.RedFormat,T.FloatType);t.minFilter=t.magFilter=T.LinearFilter;t.needsUpdate=true;return t},mt=d=>{const t=new T.DataTexture(d,MN,MN,T.RGBAFormat,T.UnsignedByteType);t.minFilter=t.magFilter=T.LinearFilter;t.needsUpdate=true;return t};
    if(!r.extensions.get('OES_texture_float_linear'))throw Error('carte graphique trop ancienne');
    this.tH=U.tH0.value=ht(H,MN);U.tH1.value=ht(m.h,m.n);U.tH2.value=ht(l.h,l.n);U.tM1.value=mt(CARTE.m1);{const n=CARTE.nz,t=new T.DataTexture(CARTE.zones,n,n,T.RGBAFormat,T.UnsignedByteType);t.minFilter=t.magFilter=T.LinearFilter;t.needsUpdate=true;U.tZone.value=t}this.tM2=U.tM2.value=mt(CARTE.m2);this.tD=U.tSolD.value=mt(SOLD);
    U.tBruit.value=texBruit(r,1024,'vec2 p=vUv;S=vec4(.5+.9*fb(p*8.,8.,6),.5+.9*fb(p*24.,24.,5),vo(p*16.,16.).x,.5+.9*fb(p*3.,3.,5));');
    this.sale=null;this.pret=false;this.marques=new Marques(r);this.maillage(scene,ombres);
  }
  salir(i0,i1,j0,j1){i0=lim(i0,0,MN-1);i1=lim(i1,0,MN-1);j0=lim(j0,0,MN-1);j1=lim(j1,0,MN-1);const s=this.sale;if(!s)this.sale=[i0,i1,j0,j1];else{s[0]=min(s[0],i0);s[1]=max(s[1],i1);s[2]=min(s[2],j0);s[3]=max(s[3],j1)}}
  // N'envoie a la carte graphique que le rectangle modifie
  envoyer(){
    if(!this.sale)return;const r=this.r,gl=r.getContext(),[i0,i1,j0,j1]=this.sale,P=r.properties;if(!P.get(this.tH).__webglTexture||!P.get(this.tD).__webglTexture)return;this.sale=null;
    gl.pixelStorei(gl.UNPACK_FLIP_Y_WEBGL,false);gl.pixelStorei(gl.UNPACK_PREMULTIPLY_ALPHA_WEBGL,false);gl.pixelStorei(gl.UNPACK_ALIGNMENT,4);gl.pixelStorei(gl.UNPACK_ROW_LENGTH,MN);gl.pixelStorei(gl.UNPACK_SKIP_PIXELS,i0);gl.pixelStorei(gl.UNPACK_SKIP_ROWS,j0);
    r.state.bindTexture(gl.TEXTURE_2D,P.get(this.tH).__webglTexture);gl.texSubImage2D(gl.TEXTURE_2D,0,i0,j0,i1-i0+1,j1-j0+1,gl.RED,gl.FLOAT,H);
    r.state.bindTexture(gl.TEXTURE_2D,P.get(this.tD).__webglTexture);gl.texSubImage2D(gl.TEXTURE_2D,0,i0,j0,i1-i0+1,j1-j0+1,gl.RGBA,gl.UNSIGNED_BYTE,SOLD);
    gl.pixelStorei(gl.UNPACK_ROW_LENGTH,0);gl.pixelStorei(gl.UNPACK_SKIP_PIXELS,0);gl.pixelStorei(gl.UNPACK_SKIP_ROWS,0);
  }
  // Applique f(k, x, z, hauteur) -> nouvelle hauteur sur un disque, en gardant l'ecart des structures posees dessus
  modeler(x,z,R,f){
    const i0=max(1,floor((x-R-MX)*2)),i1=min(MN-2,ceil((x+R-MX)*2)),j0=max(1,floor((z-R-MX)*2)),j1=min(MN-2,ceil((z+R-MX)*2));if(i0>i1||j0>j1)return;
    for(let j=j0;j<=j1;j++)for(let i=i0;i<=i1;i++){const k=i+j*MN,X=MX+(i+.5)*MP,Z=MX+(j+.5)*MP,h=H[k],n=f(k,X,Z,h);if(n!==h){const c=HC[k],b=HS[k]-c;if(b<=h+.02||b<n)HS[k]=n+c;H[k]=n}}
    this.salir(i0,i1,j0,j1);
  }
  // Beton des cours : [x, z, demi-largeur, demi-profondeur, usure]. Bords manges, plaques manquantes quand la cour est vieille
  dallage(L){const M=CARTE.m2;for(let j=0;j<MN;j++)for(let i=140;i<MN-140;i++)M[(i+j*MN)*4]=0;for(const [cx,cz,a,b,us=0] of L){const i0=max(0,floor((cx-a-2-MX)*2)),i1=min(MN-1,ceil((cx+a+2-MX)*2)),j0=max(0,floor((cz-b-2-MX)*2)),j1=min(MN-1,ceil((cz+b+2-MX)*2));for(let j=j0;j<=j1;j++)for(let i=i0;i<=i1;i++){const x=MX+(i+.5)*MP,z=MX+(j+.5)*MP,d=max(abs(x-cx)-a,abs(z-cz)-b)+gn(x*.31,z*.31)*.7,n=gn(x*.085+7,z*.085)*.7+gn(x*.27,z*.27+4)*.4,v=(1-rampe(d,-.5,.5))*(us?rampe(n,us*1.1-.75,us*1.1-.5):1);const k=(i+j*MN)*4;M[k]=max(M[k],v*255)}}this.tM2.needsUpdate=true}
  // Un trou d'explosion : fond arrondi, levre soulevee, mottes. La cour du fort resiste, et rien ne descend trop bas
  creuser(x,z,R,p){
    const be=dedans(x,z)?CARTE.m2[icm(x,z)*4]/255:0,dalle=mix(1,.30,be),fond=mix(2.9,1.5,be);p*=dalle;const g=random()*99;
    this.modeler(x,z,R*1.7,(k,X,Z,h)=>{const n=1+.22*gn(X*.9+g,Z*.9)+.12*gn(X*2.3,Z*2.3+g),d=hypot(X-x,Z-z)/(R*n);if(d>=1.7)return h;const c=d<1?-p*(1-d*d)*(1-.25*d)+p*.30*d*d*d:p*.30*exp(-(((d-1)/.27)**2)),b=k*4,q=d<1.25?1-rampe(d,.75,1.25)*.7:.3*(1-rampe(d,1.25,1.7));SOLD[b]=max(SOLD[b],255*q*(dalle<1?.8:1));SOLD[b+1]*=d<1?.25:1;return max(h+c,H0[k]-fond)});
  }
  // Un bourrelet passe sous la surface : le sol se souleve puis retombe en laissant un sillon
  bourrelet(x,z,R,h){this.modeler(x,z,R*1.5,(k,X,Z,y)=>{const d=hypot(X-x,Z-z)/R;if(d>1.5)return y;const v=h*exp(-d*d*2.2)*(1+.3*gn(X*1.7,Z*1.7));SOLD[k*4]=max(SOLD[k*4],230*exp(-d*d*1.4));return min(y+v*.35,H0[k]+h*1.1)})}
  reinit(){H.set(H0);HS.set(H0);HC.fill(0);LISSE.fill(0);SOLD.fill(0);MEUBLE.fill(0);this.dallage(this.cours||[]);this.salir(0,MN-1,0,MN-1);this.marques.vider()}
  maillage(scene,ombres){
    const M2=MAILLE,grille=trou=>{const n=M2*2+1,P=new Float32Array(n*n*3),I=[];for(let j=0;j<n;j++)for(let i=0;i<n;i++){const k=(i+j*n)*3;P[k]=i-M2;P[k+1]=0;P[k+2]=j-M2}
      for(let j=0;j<M2*2;j++)for(let i=0;i<M2*2;i++){if(trou&&abs(i-M2+.5)<M2*.4375&&abs(j-M2+.5)<M2*.4375)continue;const a=i+j*n,b=a+1,c=a+n,d=c+1;I.push(a,c,d,a,d,b)}const g=new T.BufferGeometry();g.setAttribute('position',new T.BufferAttribute(P,3));g.setIndex(I);return g};
    const pleine=grille(false),anneau=grille(true);this.niveaux=[];
    for(let k=0;k<11;k++){const c=.125*2**k,u={cen:{value:new T.Vector2()},pas:{value:c}},{m,pro}=matiereSol(u),q=new T.Mesh(k?anneau:pleine,m);q.frustumCulled=false;q.renderOrder=5;scene.add(q);const N={c,u,q};
      if(k>=1&&k<=5){const o=new T.Mesh(anneau===q.geometry&&k===1?pleine:q.geometry,pro);o.frustumCulled=false;o.cascades=k<4?3:2;ombres.scene.add(o)}this.niveaux.push(N)}
  }
  suivre(cam){for(const n of this.niveaux){const s=2*n.c;n.u.cen.value.set(round(cam.position.x/s)*s,round(cam.position.z/s)*s)}}
}

// ---------- Marques au sol : une image de la carte ou l'on peint brulures, sucs, acide et pietinement. Une autre garde la chaleur
class Marques{
  constructor(r){
    const N=4096;this.r=r;this.c=new T.WebGLRenderTarget(N,N,{depthBuffer:false,generateMipmaps:true,minFilter:T.LinearMipmapLinearFilter,magFilter:T.LinearFilter});this.c.texture.generateMipmaps=false;this.c.texture.minFilter=T.LinearFilter;U.tMarq.value=this.c.texture;
    this.h=[0,1].map(()=>new T.WebGLRenderTarget(1024,1024,{depthBuffer:false,type:T.HalfFloatType,format:T.RedFormat}));U.tChaud.value=this.h[0].texture;
    const g=new T.InstancedBufferGeometry(),n=this.n=512;g.setAttribute('position',ecranG.attributes.position);g.setIndex(ecranG.index);this.a=new Float32Array(n*12);this.b=new T.InstancedInterleavedBuffer(this.a,12,1);this.b.setUsage(T.DynamicDrawUsage);
    ['q','v','w'].forEach((k,i)=>g.setAttribute(k,new T.InterleavedBufferAttribute(this.b,4,i*4)));this.g=g;this.k=0;
    const vs='attribute vec4 q,v,w;varying vec2 p,m;varying vec4 c,e;void main(){p=position.xy;c=v;e=w;m=q.xy*.0137;float a=q.w,s=sin(a),k=cos(a);vec2 d=mat2(k,s,-s,k)*(position.xy*vec2(1.,w.y)*q.z);gl_Position=vec4((q.xy+d)/256.,0.,1.);}';
    this.m1=new T.ShaderMaterial({depthTest:false,depthWrite:false,transparent:true,blending:T.CustomBlending,blendEquation:T.MaxEquation,blendSrc:T.OneFactor,blendDst:T.OneFactor,blendEquationAlpha:T.AddEquation,blendSrcAlpha:T.OneFactor,blendDstAlpha:T.OneFactor,uniforms:{b:U.tBruit},vertexShader:vs,
      fragmentShader:`varying vec2 p,m;varying vec4 c,e;uniform sampler2D b;void main(){float r=length(p),a=atan(p.y,p.x),n=texture2D(b,p*.23+m).r,n2=texture2D(b,p*.9+m*3.).g,t=texture2D(b,vec2(a*.4775+m.x,.2+m.y)).g;
        float br=smoothstep(1.,.2,r+(n-.5)*.7+(t-.5)*.55*r);
        float rayons=texture2D(b,vec2(a*.955+m.y*7.,.6+m.x)).r,gout=smoothstep(.46,.62,n2+.55*(1.-r)*(.4+rayons)-.18);float su=max(smoothstep(.62,.30,r+(n-.5)*.8),gout*smoothstep(1.,.5,r+(rayons-.5)*.9));
        gl_FragColor=vec4(c.r*br,c.g*su,c.b*smoothstep(.95,.35,r+(n-.5)*.5),c.a*smoothstep(1.,.3,r));}`});
    this.m2=new T.ShaderMaterial({depthTest:false,depthWrite:false,transparent:true,blending:T.CustomBlending,blendEquation:T.MaxEquation,blendSrc:T.OneFactor,blendDst:T.OneFactor,uniforms:{b:U.tBruit},vertexShader:vs,fragmentShader:'varying vec2 p,m;varying vec4 c,e;uniform sampler2D b;void main(){float r=length(p),n=texture2D(b,p*.31+m).r;float f=smoothstep(1.,.1,r+(n-.5)*.8);gl_FragColor=vec4(e.x*f*f,0.,0.,1.);}'});
    this.q=new T.Mesh(g,this.m1);this.q.frustumCulled=false;this.s=new T.Scene();this.s.add(this.q);
    this.froid=new Passe('uniform sampler2D t;uniform float k;void main(){float v=texture(t,vUv).r;S=vec4(max(0.,v*exp(-k*.55)-k*.016),0.,0.,1.);}',{t:{value:null},k:{value:0}});this.t=0;this.vider();
  }
  vider(){const r=this.r,a=r.getRenderTarget(),c=new T.Color();r.getClearColor(c);const al=r.getClearAlpha();r.setClearColor(0,0);for(const t of [this.c,...this.h]){r.setRenderTarget(t);r.clear(true,false,false)}r.setClearColor(c,al);r.setRenderTarget(a);this.k=0}
  // brule, suc, acide : 0..1. pas : pietinement ajoute. chaud : lueur de braise. etire : rapport de longueur
  poser(x,z,R,brule=0,suc=0,acide=0,pas=0,chaud=0,etire=1,an=random()*TAU){if(this.k>=this.n)return;const o=this.k++*12,a=this.a;a[o]=x;a[o+1]=z;a[o+2]=R;a[o+3]=an;a[o+4]=brule;a[o+5]=suc;a[o+6]=acide;a[o+7]=pas;a[o+8]=chaud;a[o+9]=etire;if(chaud>0)this.ch=true}
  maj(dt){
    const r=this.r,ac=r.autoClear,a=r.getRenderTarget();r.autoClear=false;this.t+=dt;
    if(this.t>.12){this.froid.u.t.value=this.h[0].texture;this.froid.u.k.value=this.t;this.t=0;this.froid.vers(r,this.h[1]);this.h.reverse();U.tChaud.value=this.h[0].texture}
    if(this.k){this.g.instanceCount=this.k;this.b.clearUpdateRanges();this.b.addUpdateRange(0,this.k*12);this.b.needsUpdate=true;this.q.material=this.m1;r.setRenderTarget(this.c);r.render(this.s,camPlate);if(this.ch){this.ch=false;this.q.material=this.m2;r.setRenderTarget(this.h[0]);r.render(this.s,camPlate)}this.k=0}
    r.setRenderTarget(a);r.autoClear=ac;
  }
}

// ===== 20-sol.js
// Matiere du sol : une terre craquelee, fabriquee au chargement. Le meme reseau de fentes, a quatre tailles, de la paume a la montagne :
// de pres on voit les petites plaques, au loin elles se fondent et les grandes restent. Rien n'apparait jamais. Le relief est simule.
// Des que le terrain penche, l'argile laisse la place : eboulis de pierres sur les talus, roche en couches sur les parois, vues de cote, sans etirement.
let G_TERRAIN=null,TARG=null;
function argile(r){
  if(TARG)return TARG;
  // Distance au bord de la plaque et numero de la plaque. Repetable
  const B=GLSL_BRUIT+`vec4 pl(vec2 p,float n){vec2 i=floor(p),f=fract(p),mg,mr,mi;float md=9.;for(int y=-1;y<=1;y++)for(int x=-1;x<=1;x++){vec2 g=vec2(x,y),q=g+h2(mod(i+g,n))*.86+.07-f;float d=dot(q,q);if(d<md){md=d;mr=q;mg=g;mi=mod(i+g,n);}}
    md=9.;for(int y=-2;y<=2;y++)for(int x=-2;x<=2;x++){vec2 g=mg+vec2(x,y),q=g+h2(mod(i+g,n))*.86+.07-f;if(dot(mr-q,mr-q)>1e-5)md=min(md,dot(.5*(mr+q),normalize(q-mr)));}return vec4(md,h2(mi+3.),0.);}`;
  const t=2048,o={depthBuffer:false,wrapS:T.RepeatWrapping,wrapT:T.RepeatWrapping,minFilter:T.LinearFilter,magFilter:T.LinearFilter},a=new T.WebGLRenderTarget(t,t,{...o,type:T.HalfFloatType}),b=new T.WebGLRenderTarget(t,t,{...o,generateMipmaps:true,minFilter:T.LinearMipmapLinearFilter,anisotropy:r.capabilities.getMaxAnisotropy()});
  new Passe(B+`void main(){vec2 u=vUv;vec2 w=vec2(fb(u*9.,9.,4),fb(u*9.+3.7,9.,4));vec4 c=pl(u*11.+w*.62,11.),f=pl(u*34.+w*2.1,34.);float n=fb(u*40.,40.,4),m=fb(u*12.+1.3,12.,5);
    // Une fente large au bord, la levre qui rebique, le coeur de la plaque un peu creux
    float l=.026+.034*c.y,e=smoothstep(l*.55,l*1.05,c.x),le=exp(-max(0.,c.x-l)*19.),g=fb(u*120.,120.,4),h=e*(.76+.10*le+.15*(c.z-.5)+.07*m+.07*n+.075*g);
    float fi=step(.45,c.z)*smoothstep(.06,.16,c.x);h-=fi*.20*(1.-smoothstep(.008,.032,f.x))*e;S=vec4(clamp(h,0.,1.),c.y,e,1.);}`).vers(r,a);
  new Passe(`uniform sampler2D t;void main(){float p=1./${t}.;float h=texture(t,vUv).r,x=texture(t,vUv+vec2(p,0.)).r-texture(t,vUv-vec2(p,0.)).r,y=texture(t,vUv+vec2(0.,p)).r-texture(t,vUv-vec2(0.,p)).r;S=vec4(h,texture(t,vUv).g,clamp(vec2(-x,-y)*3.6*.5+.5,0.,1.));}`,{t:{value:a.texture}}).vers(r,b);
  a.dispose();return TARG=b.texture;
}
// La paroi, l'eboulis, et la colonne des couches. Fabriques au chargement : hauteur, teinte, relief
let TROC=null;
function roche(r){
  if(TROC)return TROC;
  const RT=[],an=r.capabilities.getMaxAnisotropy(),rep={depthBuffer:false,wrapS:T.RepeatWrapping,wrapT:T.RepeatWrapping,magFilter:T.LinearFilter},G=GLSL_BRUIT+`
    float gv(vec2 p,vec2 n){vec2 i=floor(p),f=fract(p),u=f*f*f*(f*(f*6.-15.)+10.);vec2 a=normalize(h2(mod(i,n))-.5+1e-4),b=normalize(h2(mod(i+vec2(1,0),n))-.5+1e-4),c=normalize(h2(mod(i+vec2(0,1),n))-.5+1e-4),d=normalize(h2(mod(i+1.,n))-.5+1e-4);return mix(mix(dot(a,f),dot(b,f-vec2(1,0)),u.x),mix(dot(c,f-vec2(0,1)),dot(d,f-1.),u.x),u.y)*1.5;}
    float fv(vec2 p,vec2 n,int o){float s=0.,a=.5;for(int i=0;i<o;i++){s+=a*gv(p,n);p*=2.;n*=2.;p+=mod(vec2(7.,13.),n);a*=.5;}return s;}
    // Coupures irregulieres sur une ligne : distance a celle de gauche, a celle de droite, numero
    vec3 cou(float x,float n,float g){float i=floor(x),b=i+.5+(h2(vec2(mod(i,n),g)).x-.5)*.8;if(x<b){float a=i-.5+(h2(vec2(mod(i-1.,n),g)).x-.5)*.8;return vec3(x-a,b-x,mod(i,n));}float c=i+1.5+(h2(vec2(mod(i+1.,n),g)).x-.5)*.8;return vec3(x-b,c-x,mod(i+1.,n));}
    vec4 pi_(vec2 p,float n){vec2 i=floor(p),f=fract(p),mg,mr,mi;float md=9.;for(int y=-1;y<=1;y++)for(int x=-1;x<=1;x++){vec2 g=vec2(x,y),q=g+h2(mod(i+g,n))*.9+.05-f;float d=dot(q,q);if(d<md){md=d;mr=q;mg=g;mi=mod(i+g,n);}}
      md=9.;for(int y=-2;y<=2;y++)for(int x=-2;x<=2;x++){vec2 g=mg+vec2(x,y),q=g+h2(mod(i+g,n))*.9+.05-f;if(dot(mr-q,mr-q)>1e-5)md=min(md,dot(.5*(mr+q),normalize(q-mr)));}vec2 r=h2(mi+3.),t=h2(mi+9.)-.5;return vec4(md,r,dot(mr,t)*1.5);}`;
  const faire=(t,corps,pente)=>{const a=new T.WebGLRenderTarget(t,t,{...rep,minFilter:T.LinearFilter,type:T.HalfFloatType}),b=new T.WebGLRenderTarget(t,t,{...rep,minFilter:T.LinearFilter});RT.push(b);new Passe(G+corps).vers(r,a);
    new Passe(`uniform sampler2D t;void main(){float p=1./${t}.;vec2 h=texture(t,vUv).rg;float x=texture(t,vUv+vec2(p,0.)).r-texture(t,vUv-vec2(p,0.)).r,y=texture(t,vUv+vec2(0.,p)).r-texture(t,vUv-vec2(0.,p)).r;S=vec4(h,clamp(vec2(-x,-y)*${pente.toFixed(2)}*.5+.5,0.,1.));}`,{t:{value:a.texture}}).vers(r,b);a.dispose();return b.texture};
  // Paroi, 40 m : diaclases verticales, bancs d'epaisseur inegale que les fractures interrompent, blocs en retrait, cannelures, cavites du vent
  const pa=faire(2048,`void main(){vec2 u=vUv,w=vec2(fb(u*5.,5.,4),fb(u*5.+3.1,5.,4));vec3 J=cou(u.x*12.+w.x*.9+.22*fv(u*vec2(24.,6.),vec2(24.,6.),3),12.,1.);vec2 hj=h2(vec2(J.z,5.));
    vec3 B=cou(u.y*15.+w.y*.55+(hj.x-.5)*.30,15.,2.),b=cou(u.y*52.+w.y*1.7+(hj.y-.5)*1.4,52.,8.);vec3 K=cou(u.x*31.+w.x*1.8+B.z*.37,31.,21.+B.z);vec2 hb=h2(vec2(J.z*3.+1.,B.z*7.+2.)),hk=h2(vec2(K.z+B.z*31.,3.));
    float vj=smoothstep(-.25,.20,fb(u*7.+1.7,7.,3)+.12),vb=smoothstep(-.18,.22,fb(u*6.+5.2,6.,3)),vk=smoothstep(.02,.26,fb(u*8.+9.4,8.,3)),ej=min(J.x,J.y),ek=min(K.x,K.y);
    float h=.56+.24*(hb.x-.5)*(.35+.65*vb)+.17*(hj.x-.5);
    h-=(.30*exp(-ej*ej/.0042)+.10*exp(-ej/.10))*vj;                       // grandes fractures
    h-=vb*(.24*exp(-B.x*B.x/.0060)+.10*exp(-B.x/.16))+.05*vb*exp(-B.y/.04); // chaque banc deborde au-dessus d'un creux
    h-=vk*(.12*exp(-ek*ek/.005))-vk*.10*(hk.x-.5);
    h-=.055*(1.-vb*.5)*exp(-b.x/.14)*smoothstep(-.1,.3,fb(u*vec2(9.)+2.2,9.,3)+.1);  // feuillets
    h+=.085*fv(u*vec2(44.,7.),vec2(44.,7.),4)+.12*fb(u*14.,14.,6)+.045*fb(u*70.,70.,4);
    {vec4 v=vo(u*26.+w*2.,26.);float t=smoothstep(.10,.30,fb(u*4.+7.7,4.,3))*step(.45,v.z);h-=.16*t*smoothstep(.34,.12,v.x);}
    S=vec4(clamp(h,0.,1.),clamp(.5+.55*(hb.y-.5)+.30*(hk.y-.5)*vk+.35*(hj.y-.5)+.5*fb(u*9.+4.4,9.,4),0.,1.),0.,1.);}`,5.2);
  // Eboulis, 11 m : gros blocs rares, pierres, gravier ; chaque pierre a sa pente et sa teinte
  const eb=faire(2048,`void main(){vec2 u=vUv,w=vec2(fb(u*20.,20.,3),fb(u*20.+3.7,20.,3));vec4 a=pi_(u*8.+w*.55,8.),b=pi_(u*21.+w*.75,21.),c=pi_(u*52.+w*1.1,52.);float n=fb(u*60.,60.,5),g=fb(u*210.,210.,4),m=fb(u*14.,14.,5);
    float ha=step(.86,a.y)*smoothstep(.05+.10*a.z,.13+.14*a.z,a.x)*(.44+.34*smoothstep(.05,.42,a.x)+.16*a.z+.55*a.w+.16*n),hb=step(.68,b.y)*smoothstep(.03+.16*b.z,.13+.22*b.z,b.x)*(.26+.26*smoothstep(.05,.42,b.x)+.18*b.z+.42*b.w+.10*n),hc=step(.40,c.y)*smoothstep(.03+.14*c.z,.16+.20*c.z,c.x)*(.22+.18*c.z+.20*c.w),h=max(ha,max(hb,hc));
    float t=h==ha&&ha>0.?a.z:h==hb&&hb>0.?b.z:hc>.02?.15+.7*c.z:.42+.3*m;S=vec4(clamp(h+.09*n+.10*m+.05*g+.06,0.,1.),clamp(t+.34*n+.30*g+.18*m,0.,1.),0.,1.);}`,3.4);
  // Couches : en abscisse l'altitude dans la serie (de -14 a 242 m), en ordonnee la derive laterale. Memes niveaux que la carte (desert.cjs : PO, PR, P2)
  const co=new T.WebGLRenderTarget(2048,2048,{...rep,minFilter:T.LinearFilter});RT.push(co);
  new Passe(G+`float ba(float x,float a,float b,float m){return smoothstep(a-m,a+m,x)*smoothstep(b+m,b-m,x);}
    vec4 serie(float y,float v,float g){ // schiste 0-17, falaise 17-50, banc tendre 50-55, corniche 55-65
      vec3 k1=cou(y*.62+.35*fb(vec2(v*6.,g),6.,2),997.,g+1.),k2=cou(y*2.3+.6*fb(vec2(v*9.,g+2.),9.,2),997.,g+2.),k3=cou(y*.19,997.,g+3.);float r1=h2(vec2(k1.z,g+4.)).x,r2=h2(vec2(k2.z,g+5.)).x,r3=h2(vec2(k3.z,g+6.)).x;
      vec3 s=mix(vec3(.235,.102,.062),vec3(.345,.178,.112),smoothstep(.45,.95,r2*.6+r1*.4));s=mix(s,vec3(.42,.30,.205),step(.90,r2)*.6);
      vec3 m=mix(vec3(.400,.196,.106),vec3(.470,.262,.152),r3);m*=.90+.20*r1;m=mix(m,vec3(.520,.345,.220),step(.80,r1)*.42);
      vec3 t=mix(vec3(.175,.076,.050),vec3(.290,.140,.090),r2);vec3 c=mix(vec3(.500,.335,.212),vec3(.580,.430,.300),r1*.6+r2*.4);
      float f=ba(y,17.,50.,.5),q=ba(y,50.,55.3,.35),p=ba(y,55.3,65.4,.3);vec3 o=mix(mix(mix(s,m,f),t,q),c,p);return vec4(o,(1.-f)*(1.-p)*.55+q*.45);}
    void main(){float y=vUv.x*256.-14.,v=vUv.y;vec4 a=serie(y,v,10.);if(y>66.){a=serie((y-66.)*1.05+(y>84.?0.:0.),v,40.);a.rgb*=vec3(1.06,1.02,1.02);}if(y>125.){a=serie((y-125.)*.92,v,70.);a.rgb*=vec3(.93,.90,.92);}if(y>191.)a=serie((y-191.)*.8,v,90.);S=vec4(sqrt(a.rgb),a.a);}`).vers(r,co);
  // Tout dans une seule image a quatre couches, a la place de l'argile seule : la carte graphique ne lit que seize images a la fois
  const gl=r.getContext(),P=r.properties,ar=new T.DataArrayTexture(null,2048,2048,4),tx=gl.createTexture();r.state.activeTexture(gl.TEXTURE0);r.state.bindTexture(gl.TEXTURE_2D_ARRAY,tx);gl.texStorage3D(gl.TEXTURE_2D_ARRAY,12,gl.RGBA8,2048,2048,4);
  const q=P.get(ar);q.__webglTexture=tx;q.__webglInit=true;q.__version=ar.version;[argile(r),pa,eb,co.texture].forEach((t,i)=>{const f=gl.createFramebuffer();r.state.bindFramebuffer(gl.FRAMEBUFFER,f);gl.framebufferTexture2D(gl.FRAMEBUFFER,gl.COLOR_ATTACHMENT0,gl.TEXTURE_2D,P.get(t).__webglTexture,0);r.state.bindTexture(gl.TEXTURE_2D_ARRAY,tx);gl.copyTexSubImage3D(gl.TEXTURE_2D_ARRAY,0,0,0,i,0,0,2048,2048);r.state.bindFramebuffer(gl.FRAMEBUFFER,null);gl.deleteFramebuffer(f)});
  gl.generateMipmap(gl.TEXTURE_2D_ARRAY);const p=(k,v)=>gl.texParameteri(gl.TEXTURE_2D_ARRAY,k,v);p(gl.TEXTURE_WRAP_S,gl.REPEAT);p(gl.TEXTURE_WRAP_T,gl.REPEAT);p(gl.TEXTURE_MAG_FILTER,gl.LINEAR);p(gl.TEXTURE_MIN_FILTER,gl.LINEAR_MIPMAP_LINEAR);const E=gl.getExtension('EXT_texture_filter_anisotropic');if(E)gl.texParameterf(gl.TEXTURE_2D_ARRAY,E.TEXTURE_MAX_ANISOTROPY_EXT,an);r.state.unbindTexture();for(const t of RT)t.dispose();return TROC=ar;
}
const GLSL_ROC=`
// Pendage des couches : memes nombres que PEND dans carte/desert.cjs
float pend(vec2 p){return .020*(p.x-180.)-.030*p.y+1.7*sin(p.x*.017+p.y*.006)+1.3*sin(p.y*.021+2.);}
`;
const GLSL_ARG=`uniform sampler2DArray tArg;
#define ARG(p,x,y) textureGrad(tArg,vec3(p,0.),x,y)
#define ROC(p,x,y) textureGrad(tArg,vec3(p,1.),x,y)
#define EBO(p,x,y) textureGrad(tArg,vec3(p,2.),x,y)
#define COU(p,x,y) textureGrad(tArg,vec3(p,3.),x,y)
// Fentes, du plus petit au plus grand : taille d'un motif en metres (onze plaques de cote)
const vec4 PAS=vec4(9.,61.,420.,3100.);
`;
function matiereSol(u){
  return matiere({nom:'sol',u:{...u,tArg:{value:roche(G_R.r)}},vs:'uniform vec2 cen;uniform float pas;',
    vp:`{vec2 ij=position.xz;vec2 p=cen+ij*pas;vec2 e=abs(p-oeil.xz)/(${MAILLE}.*pas);float a=smoothstep(.68,.87,max(e.x,e.y));p-=fract(abs(ij)*.5)*2.*sign(ij)*pas*a;gN=vec3(0.,1.,0.);gP=vec3(p.x,hautB(p),p.y);}`,
    fs:GLSL_ARG+GLSL_ROC+`vec3 couleurSuc(float f){return mix(vec3(.050,.052,.016),vec3(.24,.27,.035),f);}`,
    fm:`
      vec2 P=vMonde.xz,P0=P;float di=distance(vMonde,cameraPosition),e=max(.5,di*.004)*(1.+1.6*smoothstep(3.,8.,vMonde.y-50.));bool ici=max(abs(P.x),abs(P.y))<254.;
      vec3 N0=ici?normalize(vec3(hautB(P-vec2(e,0.))-hautB(P+vec2(e,0.)),2.*e,hautB(P-vec2(0.,e))-hautB(P+vec2(0.,e)))):normaleSol(P,max(dot(P,P)>1e6?32.:4.,e));Ng=N0;
      float pente=1.-N0.y;vec4 g1=texture(tBruit,P/143.),g2=texture(tBruit,P/31.+.37),mk=vec4(0.),dd=vec4(0.),m2=vec4(0.,0.,0.,1.);float ch=0.,piste=0.;vec4 zo=texture(tZone,(P+2048.)/4096.);float sa=zo.r,sel=zo.g;
      if(ici){vec2 q=(P+256.)/512.;mk=texture(tMarq,q);ch=texture(tChaud,q).r;dd=texture(tSolD,q);m2=texture(tM2,q);vec4 m1=texture(tM1,q);sa=mix(m1.r,sa,smoothstep(232.,252.,max(abs(P.x),abs(P.y))));piste=max(m1.a,smoothstep(.15,.9,mk.a)*.8);}
      // Le camp a ete pietine : la poussiere a rempli les fentes. Les roues de la caravane ont laisse leurs ornieres, du sud jusqu'ici
      float orn=0.;if(dot(P,P)<78400.){float cp=smoothstep(29.,10.,length(P)+(g2.g-.5)*17.+(g1.r-.5)*9.),xc=3.+15.*sin(P.y*.019+.4)+.09*P.y;for(int i=0;i<3;i++){float o=P.x-xc-float(i)*3.4*sin(P.y*.0085+float(i)*2.1)-float(i-1)*1.7,t=abs(abs(o)-1.05);orn=max(orn,smoothstep(.34,.13,t));}orn*=smoothstep(9.,24.,P.y)*smoothstep(270.,190.,P.y)*(.55+.45*smoothstep(.3,.6,g2.r));piste=max(piste,max(cp*.92,orn*.9));}
      float bet=m2.r*(1.-smoothstep(.25,.7,dd.r)),fouille=smoothstep(.10,.62,dd.r+(g2.g-.5)*.35),ossu=smoothstep(.10,.70,dd.g+(g2.r-.5)*.3);
      // Ce que le terrain montre selon sa pente : argile a plat, eboulis (kr) des vingt degres, paroi (fa) au-dela de quarante-cinq. ter : pres du puits, une pente est de la terre remuee
      float rc=length(P0),haute=vMonde.y-50.,nordi=-(P0.y+150.+max(0.,P0.x-150.)*.80),mt=max(smoothstep(-20.,90.,nordi),smoothstep(205.,290.,haute+(g1.r-.5)*60.)),ter=1.-smoothstep(98.,124.,rc);
      float kr=smoothstep(.045,.125,pente);if(rc>240.)kr=max(kr,smoothstep(10.,30.,haute+(g1.g-.5)*16.)*smoothstep(240.,330.,rc));
      float fl=mt*(1.-.45*smoothstep(900.,3000.,rc)),fa=smoothstep(mix(.285,mix(.050,.115,fl),mt),mix(.46,mix(.140,.235,fl),mt),pente+(g2.r-.5)*.07+(g1.g-.5)*.10*mt)*(1.-ter);
      // Le sable couvre les fentes, par langues ; il glisse des pentes
      sa=smoothstep(.34,.70,sa+(g2.g-.5)*.42+(g1.r-.5)*.30)*(1.-smoothstep(.10,.28,pente))*(1.-fouille)*(1.-bet)*(1.-smoothstep(.55,1.,kr)*.8);
      // Relief simule : le regard descend dans les fentes. La profondeur s'eteint doucement avec la distance
      vec2 dx=dFdx(P),dy=dFdy(P);float creux=.17*(1.-.86*piste)*(1.-fouille*.8)*(1.-ossu)*mix(1.,.16,bet)*(1.-sa)*(1.-kr)*smoothstep(46.,14.,di);
      if(creux>.004){float vn=max(dot(V,N0),.16);vec2 d=(V-N0*dot(V,N0)).xz/vn*creux;const int NP=11;float k=0.,hp=1.,h=1.;vec2 q=P;for(int i=0;i<NP;i++){k=float(i+1)/float(NP);vec2 p=P-d*k;hp=h;h=ARG(p/PAS.x,dx/PAS.x,dy/PAS.x).r*.42+ARG(p/PAS.y+.31,dx/PAS.y,dy/PAS.y).r*.58;if(h>1.-k)break;}float ka=k-1./float(NP),kb=k;for(int i=0;i<4;i++){float km=(ka+kb)*.5;vec2 p=P-d*km;h=ARG(p/PAS.x,dx/PAS.x,dy/PAS.x).r*.42+ARG(p/PAS.y+.31,dx/PAS.y,dy/PAS.y).r*.58;if(h>1.-km)kb=km;else ka=km;}P-=d*kb;}
      vec4 a1=vec4(.8,.5,.5,.5),a2=a1,a3=a1,a4=a1;if(kr<.996){a1=ARG(P/PAS.x,dx/PAS.x,dy/PAS.x);a2=ARG(P/PAS.y+.31,dx/PAS.y,dy/PAS.y);a3=ARG(P/PAS.z+.17,dx/PAS.z,dy/PAS.z);a4=ARG(P/PAS.w+.53,dx/PAS.w,dy/PAS.w);}
      float hh=a1.r*.45+a2.r*.55,loin=smoothstep(180.,900.,di);
      // Les fentes creusent la couleur ; chaque plaque a la sienne
      // Une fente plus fine qu'un pixel ne se dessine plus : elle assombrit a peine l'ensemble
      vec4 fi4=vec4(max(length(dx),length(dy)))*11./PAS,vu=1.-smoothstep(vec4(.07),vec4(.26),fi4);
      float f1=mix(.86,smoothstep(.12,.52,a1.r),vu.x),f2=mix(.86,smoothstep(.10,.50,a2.r),vu.y),f3=mix(.90,smoothstep(.06,.46,a3.r),vu.z),f4=mix(.92,smoothstep(.04,.42,a4.r),vu.w);
      float ton=(a1.g-.5)*.34+(a2.g-.5)*.40+(a3.g-.5)*.34+(g1.r-.5)*.9+(g2.r-.5)*.35;
      alb=mix(vec3(.232,.160,.103),vec3(.452,.352,.245),smoothstep(-.42,.46,ton));alb=mix(alb,vec3(.365,.190,.098),smoothstep(.50,.72,g1.g+(a3.g-.5)*.3)*.62);
      float fe=mix(.13,1.,f1)*mix(.16,1.,f2);fe=mix(fe,1.,max(.72*piste,sa));fe*=mix(.34,1.,f3)*mix(.50,1.,f4);alb*=mix(fe,sqrt(fe),loin*.5);rug=.93-.14*a1.r;ao=mix(.30,1.,f1)*mix(.32,1.,f2)*mix(.7,1.,f3);ao=mix(ao,1.,sa*.85);
      vec2 n1=(a1.ba*2.-1.)*1.05+(a2.ba*2.-1.)*1.25+(a3.ba*2.-1.)*1.0+(a4.ba*2.-1.)*1.1;n1*=(1.-.74*piste)*(1.-sa);
      // Sable : dore, ride par le vent. Les rides fines se perdent vite, les grandes portent loin
      if(sa>.003){vec2 w=normalize(vent),q=P0;float hu=texture(tBruit,q/57.).r,u=dot(q,w),v=dot(q,vec2(-w.y,w.x)),f1_=u*13.5+sin(v*1.3+hu*9.)*1.3+hu*14.,f2_=u*1.45+sin(v*.21+hu*7.)*1.7+hu*11.,k1=smoothstep(34.,7.,di),k2=smoothstep(420.,60.,di);
        vec3 c=mix(vec3(.500,.335,.180),vec3(.640,.465,.285),smoothstep(.25,.75,g2.r*.6+hu*.4));c*=1.+.10*sin(f2_)*k2+.09*sin(f1_)*k1;alb=mix(alb,c,sa);rug=mix(rug,.96,sa);n1+=w*(cos(f1_)*.30*k1+cos(f2_)*.17*k2)*sa;hh=mix(hh,.7,sa);}
      // Sel : une croute blanche en polygones, un peu luisante
      if(sel>.003){float s=sel*smoothstep(.2,.55,sel+(g2.g-.5)*.5);vec3 c=vec3(.70,.655,.585)*(.80+.30*g1.r);c=mix(c*1.12,c,smoothstep(.0,.35,a2.r));alb=mix(alb,c,s);rug=mix(rug,.62,s);n1*=1.-.6*s;}
      // Des filets de sable courent sur le sol, dans le sens du vent
      {vec2 w=normalize(vent);float u=dot(P0,w),v=dot(P0,vec2(-w.y,w.x)),s=texture(tBruit,vec2(u*.011-temps*(.10+.16*sab),v*.052)).r*.62+texture(tBruit,vec2(u*.034-temps*(.21+.30*sab),v*.13+.5)).g*.38;float k=smoothstep(.60-.13*sab,.80-.10*sab,s)*(.26+.62*sab)*smoothstep(420.,90.,di)*(1.-smoothstep(.05,.2,pente))*(1.-pluie);alb=mix(alb,vec3(.62,.46,.29),k);NN=N0;}
      // Depuis que l'eau est sortie, la terre reste sombre autour du puits, et quelque chose y pousse
      if(eau>.01){float r=length(P0),b=eau*smoothstep(30.+g1.r*16.-8.,9.,r+(g2.g-.5)*9.),v=b*smoothstep(.40,.62,g2.r*.6+a2.g*.25+g1.g*.35)*(1.-bet);alb*=1.-.45*b*(1.-bet*.6);rug=mix(rug,.62,b);alb=mix(alb,mix(vec3(.060,.085,.028),vec3(.165,.190,.060),a1.g*.6+.4*g2.g),v*.80);hh=mix(hh,.75,v*.6);}
      // La piste : la poussiere comble les fentes
      alb=mix(alb,vec3(.435,.335,.228)*(.78+.38*g2.g),piste*.56);if(orn>.01){float cr=texture(tBruit,vec2(P0.x*.9,P0.y*2.6)).r;alb*=1.-orn*(.20+.22*smoothstep(.45,.6,cr)*smoothstep(40.,8.,di));}
      // Terre fraiche des trous : sombre, humide, en mottes
      {float mo=texture(tBruit,P*.83).g*.55+texture(tBruit,P*2.7+.4).g*.45;alb=mix(alb,mix(vec3(.034,.023,.016),vec3(.120,.080,.052),smoothstep(.30,.72,mo)),fouille);rug=mix(rug,.86,fouille);n1=mix(n1,(texture(tBruit,P*.83+.5).rg-.5)*2.6,fouille*.8);ao*=mix(1.,.55+.6*mo,fouille);hh=mix(hh,mo,fouille);}
      // Charnier : debris de carapaces, bruns et luisants
      if(ossu>.002){vec4 c=ARG(P/2.6,dx/2.6,dy/2.6);alb=mix(alb,mix(vec3(.022,.012,.009),vec3(.135,.052,.026),c.g)*(.35+.75*smoothstep(.1,.6,c.r)),ossu);rug=mix(rug,.34+.3*c.g,ossu);n1=mix(n1,(c.ba*2.-1.)*2.2,ossu);hh=mix(hh,c.r,ossu);}
      // Beton de la base : dalles de trois metres, joints, taches
      if(bet>.01){vec2 j=abs(fract(P/3.)-.5)*3.,jw=max(abs(dx),abs(dy));float jo=max(smoothstep(1.5-.030-jw.x,1.5-.012,j.x)*(.03/(.03+jw.x)),smoothstep(1.5-.030-jw.y,1.5-.012,j.y)*(.03/(.03+jw.y)));vec2 c=floor(P/3.);float hc=fract(sin(dot(c,vec2(12.98,78.23)))*43758.5),fi=(1.-smoothstep(.0,.055,a2.r))*vu.y;
        vec3 b=mix(vec3(.150,.146,.138),vec3(.300,.290,.268),clamp(.45+(hc-.5)*.35+(g2.r-.5)*1.1+(g1.g-.5)*.7,0.,1.));b*=mix(1.,.24,jo)*mix(1.,.40,fi);b=mix(b,vec3(.330,.275,.205),smoothstep(.50,.78,g2.g+(g1.r-.5)*.4)*.5);
        alb=mix(alb,b,bet);rug=mix(rug,.80-.12*g2.g,bet);n1=mix(n1,n1*.14+(texture(tBruit,P*1.9).rg-.5)*.18,bet);ao=mix(ao,1.-.5*jo-.4*fi,bet);hh=mix(hh,.62-.5*jo-.4*fi,bet);}
      NN=normalize(vec3(N0.x+n1.x*N0.y,N0.y,N0.z+n1.y*N0.y));
      // ---------- La roche. Eboulis vu d'en haut, paroi vue de cote ; les couches ont une altitude, la meme que dans la carte
      vec2 pg=P;if(kr>.004){
        vec2 yy=vec2(dFdx(vMonde.y),dFdy(vMonde.y)),e1=P0/11.,e2=P0/47.+.41;vec4 s1=EBO(e1,dx/11.,dy/11.),s2=EBO(e2,dx/47.,dy/47.);s2=mix(vec4(.27,.5,.5,.5),s2,mix(.30,1.,smoothstep(22.,95.,di)));float ec=haute-pend(P0),hr=s1.r*.55+s2.r*.45,gr1=textureGrad(tBruit,P0/9.,dx/9.,dy/9.).g;
        // Eboulis du plateau : la terre rouge des schistes et les pierres claires tombees de la falaise. Ceux du nord sont plus gris
        vec3 fin=mix(vec3(.300,.160,.098),vec3(.385,.236,.150),g2.g*.7+g1.r*.5),pie=mix(vec3(.190,.092,.060),vec3(.500,.318,.205),s1.g*.5+s2.g*.5);
        vec3 fiN=mix(vec3(.170,.108,.076),vec3(.270,.180,.122),g1.r*.8+g2.g*.4),piN=mix(vec3(.095,.060,.046),vec3(.270,.180,.128),s1.g*.6+s2.g*.4);fin=mix(fin,fiN,mt);pie=mix(pie,piN,mt);{vec4 v=textureGrad(tBruit,P0/430.+.2,dx/430.,dy/430.);float k=mix(.72,1.30,smoothstep(.34,.66,v.r*.6+v.g*.4));fin*=k;pie*=mix(1.,k,.6);}
        float cp=smoothstep(.14,.36,hr+(g2.r-.5)*.55+(gr1-.5)*.25);vec3 ct=mix(fin*(.70+.40*s1.r)*(.80+.34*s2.r),pie,cp*.90);float at=mix(.45,1.,smoothstep(.08,.42,s1.r))*mix(.50,1.,smoothstep(.06,.40,s2.r)),rt=.95;vec2 nt=((s1.ba*2.-1.)*1.25+(s2.ba*2.-1.)*1.35)*mix(.7,1.,cp);
        // Terre remuee par le joueur : tassee a la pelle, mottes, quelques cailloux
        if(ter>.01){float mo=textureGrad(tBruit,P0*.41,dx*.41,dy*.41).g*.6+gr1*.4,li=textureGrad(tBruit,vec2(vMonde.y*.55+(g2.r-.5)*.8,.31),vec2(yy.x*.55,0.),vec2(yy.y*.55,0.)).g;vec4 s3=EBO(P0/2.9+.2,dx/2.9,dy/2.9);vec3 c=mix(vec3(.205,.138,.090),vec3(.375,.272,.186),smoothstep(.28,.72,mo*.62+li*.38));c=mix(c,c*mix(.80,1.26,s3.g),smoothstep(.24,.50,s3.r)*.55);ct=mix(ct,c*(.86+.34*s3.r),ter);nt=mix(nt,(s3.ba*2.-1.)*.75+(textureGrad(tBruit,P0*.41+.5,dx*.41,dy*.41).rg-.5)*1.5,ter);at=mix(at,.62+.38*smoothstep(.03,.34,s3.r),ter);}
        vec3 Nr=normalize(N0+vec3(nt.x,0.,nt.y)*.85);
        if(fa>.004){
          // Deux plans verticaux, un seul le plus souvent. Au nord les blocs sont trois fois plus grands
          float wx=smoothstep(.40,.60,abs(N0.x)/(abs(N0.x)+abs(N0.z)+1e-4)),ek=mix(1.,.30,mt),lo_=smoothstep(700.,1500.,rc)*mt;vec4 p1=vec4(0.),p2=vec4(0.);float pt=0.,np=smoothstep(75.,18.,di)*(1.-mt);vec4 p3=vec4(.5);vec3 tl=vec3(0.);
          for(int i=0;i<2;i++){float w=i==0?wx:1.-wx;if(w<.02)continue;vec2 q=vec2(i==0?P0.y:P0.x,vMonde.y-pend(P0)*(1.-mt))*ek,qx=vec2(i==0?dx.y:dx.x,yy.x)*ek,qy=vec2(i==0?dy.y:dy.x,yy.y)*ek;q.x+=float(i)*17.3;
            vec4 u=ROC(q/40.,qx/40.,qy/40.),v=vec4(.5);if(lo_<.99)v=ROC(q/9.7+.37,qx/9.7,qy/9.7);if(lo_>.01)v=mix(v,ROC(q/430.+.13,qx/430.,qy/430.),lo_);p1+=u*w;p2+=v*w;if(np>.01){vec4 z=mix(vec4(.55,.5,.5,.5),ROC(q/2.3+.61,qx/2.3,qy/2.3),np);p3=mix(p3,z,p3.r==.5&&i==0?1.:w);tl+=(i==0?vec3(0.,0.,1.):vec3(1.,0.,0.))*(z.b*2.-1.)*.8*w;}tl+=(i==0?vec3(0.,0.,1.):vec3(1.,0.,0.))*((u.b*2.-1.)*mix(1.25,2.3,mt)+(v.b*2.-1.)*mix(.9,1.3+1.2*lo_,mt))*w;
            const vec2 k1=vec2(.021,.0024),k2=vec2(.083,.0065);pt+=w*(textureGrad(tBruit,q*k1+vec2(0.,.4),qx*k1,qy*k1).r*.58+textureGrad(tBruit,q*k2,qx*k2,qy*k2).g*.42);}
          // La couche ondule un peu, et la fracture la decale a peine
          float es=ec+(g1.a-.5)*3.2+(p1.g-.5)*1.3+(p2.g-.5)*.5;vec4 cs=COU(vec2((es+14.)/256.,g1.g*1.7),vec2(yy.x/256.,0.),vec2(yy.y/256.,0.));vec3 c=cs.rgb*cs.rgb;c*=.74+.52*p1.g;c*=.86+.28*p2.g;if(np>.01)c*=1.+((p3.r-.55)*.85+(p3.g-.5)*.30)*np;c=mix(c,c*vec3(1.10,.96,.86),smoothstep(.4,.7,g2.g)*.5);
          // Patine du desert : elle coule du haut des falaises. Les cassures fraiches sont plus claires
          float ht=smoothstep(14.,46.,ec)*(1.-smoothstep(50.,53.,ec))+smoothstep(82.,108.,ec)*(1.-smoothstep(109.,113.,ec)),pa=smoothstep(.47,.68,pt+(ht-.6)*.16)*(.35+.65*ht);c=mix(c,c*vec3(.40,.36,.38),pa*.80);c=mix(c,c*vec3(1.20,1.24,1.26),smoothstep(.36,.24,pt)*.55);
          // Ombre des corniches : le banc tendre est en retrait sous la corniche
          float om=smoothstep(47.5,54.6,es)*(1.-smoothstep(54.9,55.6,es))+.8*smoothstep(105.,111.,es)*(1.-smoothstep(111.4,112.2,es));
          // La montagne : une roche sombre, plissee, fracturee en grands pans
          if(mt>.004){float yn=vMonde.y+P0.x*.34+P0.y*.12+(g1.a-.5)*60.,yx=yy.x+dx.x*.34+dx.y*.12,yz=yy.y+dy.x*.34+dy.y*.12,b1=textureGrad(tBruit,vec2(yn*.0041+.13,.371),vec2(yx*.0041,0.),vec2(yz*.0041,0.)).r,b2=textureGrad(tBruit,vec2(yn*.017+.7,.83),vec2(yx*.017,0.),vec2(yz*.017,0.)).g;vec3 n=mix(vec3(.105,.066,.052),vec3(.225,.142,.100),smoothstep(.28,.72,b1*.6+p1.g*.4));n=mix(n,vec3(.215,.105,.070),smoothstep(.55,.72,b2)*.65);n=mix(n,vec3(.33,.235,.165),smoothstep(.62,.78,b1*.4+b2*.6)*.45);n*=.72+.56*p2.g;n*=mix(1.,.62,smoothstep(.46,.66,pt)*.7);c=mix(c,n,mt);om*=1.-mt;}
          float cr=mix(.40,1.,smoothstep(.14,.54,p1.r))*mix(.62,1.,smoothstep(.12,.50,p2.r));pg=wx>.5?vec2(P0.y,vMonde.y):vec2(P0.x,vMonde.y);c*=mix(cr,sqrt(cr),smoothstep(300.,1400.,di))*(1.-.62*om);float ap=mix(.42,1.,smoothstep(.18,.58,p1.r))*mix(.6,1.,smoothstep(.15,.5,p2.r))*(1.-.5*om);
          vec3 Np=normalize(N0+tl+vec3(0.,1.,0.)*((p1.a*2.-1.)*mix(1.25,2.0,mt)+(p2.a*2.-1.)*mix(.9,1.2+.8*lo_,mt)+(p3.a*2.-1.)*.8*np-.45*om));
          // Les pierres s'accrochent aux replats : la limite suit les blocs
          float ff=clamp(fa*1.5-.25+(p1.r-.5)*.8*(1.-abs(fa*2.-1.)),0.,1.);ct=mix(ct,c,ff);at=mix(at,ap,ff);Nr=normalize(mix(Nr,Np,ff));rt=mix(rt,.88,ff);}
        // Passage de l'argile a la pierre : les plus hautes affleurent d'abord
        float kk=clamp(kr*1.7-.35+(hr-.35)*1.1*(1.-abs(kr*2.-1.)),0.,1.)*(1.-ossu)*(1.-bet);ct=mix(ct,ct*vec3(.42,.38,.36),fouille*mix(.9,.35,ter));alb=mix(alb,ct,kk);ao=mix(ao,at,kk);rug=mix(rug,rt,kk);NN=normalize(mix(NN,Nr,kk));hh=mix(hh,.6,kk);
      }
      // Sel et givre sur les plus hautes cimes
      if(vMonde.y>860.){float ne=smoothstep(1000.,1350.,vMonde.y+(g1.r-.5)*260.)*smoothstep(.62,.26,pente*1.4+(g2.g-.5)*.3);alb=mix(alb,vec3(.60,.59,.60),ne*.75);NN=normalize(mix(NN,N0,ne*.5));}
      // Grain de la terre, tout pres
      {float gr=smoothstep(26.,5.,di)*(1.-bet*.5);vec2 g=texture(tBruit,pg*1.7).rg+texture(tBruit,pg*6.3+.3).gr-1.;NN=normalize(NN+vec3(g.x,0.,g.y)*.42*gr);alb*=1.+(texture(tBruit,pg*3.9).g-.5)*.62*gr;}
      // Eau : creux et pluie
      float hum=max(pluie,.0)*smoothstep(.55,.95,N0.y),flaque=hum*smoothstep(.50,.24,hh+(g2.r-.5)*.5)*smoothstep(.96,.995,N0.y);alb*=1.-.42*hum;rug=mix(rug,rug*.55,hum);rug=mix(rug,.05,flaque);NN=normalize(mix(NN,N0,flaque*.92));
      // Brulure, sucs, acide, braises : tout ce qui coule va dans les fentes
      float bru=mk.r*(.75+.5*(.5-hh)),su=smoothstep(.25,.60,mk.g*(.50+.95*(1.-hh)));alb=mix(alb,vec3(.018,.016,.015)*(.6+hh),clamp(bru*1.1,0.,.94));rug=mix(rug,.92,bru);
      vec3 cs=couleurSuc(smoothstep(.55,1.,mk.g)*.7);alb=mix(alb,cs*(.6+.5*hh),su*.93);rug=mix(rug,.16+.25*hh,su);NN=normalize(mix(NN,N0,su*.35));
      float ac=smoothstep(.2,.7,mk.b);alb=mix(alb,vec3(.20,.24,.02),ac*.7);rug=mix(rug,.2,ac);lum+=vec3(.16,.24,.01)*ac*(.5+.5*texture(tBruit,P*.4+temps*.03).r)*.5;
      float br=max(0.,ch*(.34*ch+1.30*smoothstep(.66,.14,hh))-.05);lum+=vec3(3.4,.62,.07)*br*br*2.4*(.75+.35*texture(tBruit,P*.7+temps*.11).g);
      ao*=.35+.65*m2.a;F0=.03;`});
}

// ===== 30-ciel.js
// Le ciel et l'heure. La partie va d'une fin d'apres-midi a l'aube suivante : chaque instant est un melange de deux ambiances.
// so : azimut (0 = nord, vers l'est) et hauteur de l'astre. br : brume basse, altitude, hauteur, brume lointaine. vo : poussiere eclairee
const C3=(r,g,b)=>new T.Color(r,g,b),HEURES=[
  {t:0,nom:'fin d’après-midi',so:[232,27],sc:C3(1,.83,.62),si:5.4,z:C3(.115,.235,.46),h:C3(.60,.60,.58),lu:C3(1.0,.66,.36),sol:C3(.20,.165,.12),bc:C3(.40,.43,.46),bs:C3(.95,.58,.27),br:[.0011,46,24,.52e-6],vo:.85,nu:.40,nc:C3(.92,.84,.76),et:0,lune:0,nuit:0,pluie:0,ex:1},
  {t:2,nom:'soir',so:[246,15],sc:C3(1,.63,.34),si:4.9,z:C3(.10,.17,.36),h:C3(.72,.52,.38),lu:C3(1.25,.55,.20),sol:C3(.17,.125,.09),bc:C3(.40,.34,.33),bs:C3(1.15,.50,.18),br:[.0013,46,22,.60e-6],vo:1.15,nu:.46,nc:C3(1.0,.66,.46),et:0,lune:0,nuit:0,pluie:0,ex:1.05},
  {t:3.4,nom:'couchant',so:[256,5.4],sc:C3(1,.36,.12),si:3.6,z:C3(.055,.075,.20),h:C3(.62,.27,.15),lu:C3(1.35,.36,.10),sol:C3(.085,.06,.055),bc:C3(.26,.17,.17),bs:C3(1.05,.30,.09),br:[.0018,46,20,.66e-6],vo:1.45,nu:.52,nc:C3(.95,.40,.24),et:.05,lune:0,nuit:.25,pluie:0,ex:1.25},
  {t:4.1,nom:'crépuscule',so:[260,-4],sc:C3(1,.3,.1),si:0,z:C3(.022,.036,.095),h:C3(.17,.105,.12),lu:C3(.42,.12,.07),sol:C3(.030,.026,.032),bc:C3(.075,.066,.085),bs:C3(.16,.06,.03),br:[.0020,46,20,.72e-6],vo:1.0,nu:.55,nc:C3(.24,.14,.15),et:.5,lune:0,nuit:.8,pluie:0,ex:1.75},
  {t:4.12,nom:'crépuscule',so:[-48,36],sc:C3(.42,.58,1),si:0,z:C3(.022,.036,.095),h:C3(.17,.105,.12),lu:C3(.42,.12,.07),sol:C3(.030,.026,.032),bc:C3(.075,.066,.085),bs:C3(.02,.03,.05),br:[.0020,46,20,.72e-6],vo:.8,nu:.55,nc:C3(.24,.14,.15),et:.5,lune:1,nuit:.8,pluie:0,ex:1.75},
  {t:5,nom:'nuit',so:[-42,40],sc:C3(.42,.58,1),si:1.15,z:C3(.0065,.012,.030),h:C3(.026,.037,.058),lu:C3(.03,.05,.09),sol:C3(.011,.012,.016),bc:C3(.020,.027,.041),bs:C3(.035,.055,.095),br:[.0019,46,22,.75e-6],vo:1.0,nu:.42,nc:C3(.060,.080,.120),et:1,lune:1,nuit:1,pluie:0,ex:2.55},
  {t:6.4,nom:'nuit',so:[-30,43],sc:C3(.42,.58,1),si:1.05,z:C3(.0060,.011,.027),h:C3(.024,.034,.053),lu:C3(.03,.05,.09),sol:C3(.011,.012,.016),bc:C3(.020,.027,.040),bs:C3(.035,.055,.095),br:[.0023,46,24,.85e-6],vo:1.0,nu:.62,nc:C3(.056,.074,.112),et:.7,lune:1,nuit:1,pluie:.15,ex:2.55},
  {t:7,nom:'orage',so:[-26,44],sc:C3(.42,.56,.92),si:.55,z:C3(.008,.011,.018),h:C3(.030,.038,.050),lu:C3(.03,.04,.06),sol:C3(.010,.012,.015),bc:C3(.024,.031,.041),bs:C3(.018,.026,.04),br:[.0036,48,28,1.4e-6],vo:.7,nu:.97,nc:C3(.050,.062,.082),et:0,lune:.15,nuit:1,pluie:1,ex:2.8},
  {t:8.1,nom:'fin d’orage',so:[-20,40],sc:C3(.42,.58,1),si:.70,z:C3(.009,.015,.032),h:C3(.040,.052,.074),lu:C3(.05,.05,.08),sol:C3(.012,.013,.017),bc:C3(.030,.038,.054),bs:C3(.03,.04,.065),br:[.0031,47,22,1.1e-6],vo:.9,nu:.72,nc:C3(.066,.080,.110),et:.35,lune:.7,nuit:1,pluie:.3,ex:2.5},
  {t:8.9,nom:'avant l’aube',so:[-16,38],sc:C3(.42,.58,1),si:0,z:C3(.020,.034,.080),h:C3(.150,.120,.140),lu:C3(.40,.20,.16),sol:C3(.022,.022,.028),bc:C3(.070,.072,.092),bs:C3(.10,.06,.05),br:[.0027,46,18,.95e-6],vo:.9,nu:.55,nc:C3(.20,.16,.19),et:.35,lune:0,nuit:.75,pluie:0,ex:1.8},
  {t:8.92,nom:'avant l’aube',so:[142,-2],sc:C3(1,.46,.24),si:0,z:C3(.020,.034,.080),h:C3(.150,.120,.140),lu:C3(.40,.20,.16),sol:C3(.022,.022,.028),bc:C3(.070,.072,.092),bs:C3(.10,.06,.05),br:[.0027,46,18,.95e-6],vo:.9,nu:.55,nc:C3(.20,.16,.19),et:.35,lune:0,nuit:.75,pluie:0,ex:1.8},
  {t:9.6,nom:'aube',so:[148,11],sc:C3(1,.55,.30),si:3.4,z:C3(.070,.120,.27),h:C3(.62,.38,.32),lu:C3(1.3,.52,.24),sol:C3(.085,.066,.062),bc:C3(.26,.22,.25),bs:C3(1.0,.42,.20),br:[.0024,46,18,.8e-6],vo:1.6,nu:.40,nc:C3(.95,.55,.45),et:.02,lune:0,nuit:.12,pluie:0,ex:1.25},
  {t:11,nom:'matin',so:[160,33],sc:C3(1,.80,.60),si:5.2,z:C3(.12,.24,.47),h:C3(.66,.60,.56),lu:C3(1.1,.70,.42),sol:C3(.19,.16,.12),bc:C3(.42,.42,.45),bs:C3(.95,.60,.34),br:[.0022,46,22,.6e-6],vo:1.0,nu:.30,nc:C3(.98,.86,.78),et:0,lune:0,nuit:0,pluie:0,ex:1.02},
  {t:12,nom:'midi',so:[184,62],sc:C3(1,.95,.86),si:6.6,z:C3(.085,.215,.50),h:C3(.66,.68,.66),lu:C3(.62,.56,.46),sol:C3(.26,.215,.155),bc:C3(.54,.53,.50),bs:C3(.50,.42,.30),br:[.0013,46,26,.62e-6],vo:.55,nu:.16,nc:C3(1.0,.97,.92),et:0,lune:0,nuit:0,pluie:0,ex:.90},
  {t:12.8,nom:'midi',so:[196,60],sc:C3(1,.93,.82),si:6.4,z:C3(.095,.21,.47),h:C3(.70,.67,.60),lu:C3(.70,.56,.40),sol:C3(.26,.21,.15),bc:C3(.56,.51,.44),bs:C3(.60,.46,.30),br:[.0020,46,26,.80e-6],vo:.7,nu:.20,nc:C3(1.0,.95,.86),et:0,lune:0,nuit:0,pluie:0,ex:.92,sab:.15},
  {t:14,nom:'tempête de sable',so:[214,38],sc:C3(1,.66,.36),si:1.5,z:C3(.24,.150,.075),h:C3(.46,.29,.15),lu:C3(.60,.32,.12),sol:C3(.12,.078,.045),bc:C3(.44,.285,.155),bs:C3(.55,.30,.12),br:[.0330,50,46,7e-6],vo:.55,nu:.98,nc:C3(.40,.26,.14),et:0,lune:0,nuit:.10,pluie:0,ex:1.12,sab:1},
  {t:15,nom:'tempête de sable',so:[222,34],sc:C3(1,.60,.30),si:1.3,z:C3(.20,.120,.060),h:C3(.40,.24,.12),lu:C3(.55,.28,.10),sol:C3(.10,.065,.040),bc:C3(.38,.235,.125),bs:C3(.50,.26,.10),br:[.0380,50,50,8e-6],vo:.55,nu:.98,nc:C3(.34,.21,.11),et:0,lune:0,nuit:.16,pluie:0,ex:1.2,sab:1},
];for(const h of HEURES)h.sab??=0;
class Ciel{
  constructor(scene,rendu){
    this.scene=scene;this.r=rendu;this.so=new T.DirectionalLight(0xffffff,3);scene.add(this.so,this.so.target);
    this.u={z:{value:C3(0,0,0)},h:{value:C3(0,0,0)},lu:{value:C3(0,0,0)},sol:{value:C3(0,0,0)},nc:{value:C3(0,0,0)},p:{value:new T.Vector4()},astre:{value:new T.Color()},eclair:{value:0},temps:U.temps,soleil:U.soleilDir,br:U.tBruit,envi:{value:0},sab:U.sab,brumeC:U.brumeC,brumeS:U.brumeS};
    this.dome=new T.Mesh(new T.SphereGeometry(9000,48,32),new T.ShaderMaterial({side:T.BackSide,depthWrite:false,uniforms:this.u,
      vertexShader:'varying vec3 v;void main(){v=position;vec4 p=projectionMatrix*mat4(mat3(viewMatrix))*vec4(position,1.);gl_Position=p.xyww;}',
      fragmentShader:`varying vec3 v;uniform vec3 z,h,lu,sol,nc,astre,soleil,brumeC,brumeS;uniform vec4 p;uniform float temps,eclair,envi,sab;uniform sampler2D br;
      float hs(vec2 q){return fract(sin(dot(q,vec2(12.9898,78.233)))*43758.5453);}
      float nuage(vec2 q,vec2 t){float a=texture2D(br,q*.052+t).a*.60+texture2D(br,q*.155+t*2.1).r*.27+texture2D(br,q*.46+t*3.1).g*.13;return a;}
      void main(){vec3 d=normalize(v);float y=max(d.y,0.),s=max(dot(d,soleil),0.),az=max(dot(normalize(d.xz+1e-5),normalize(soleil.xz+1e-5)),0.);
        // Degrade : la lumiere rasante colore l'horizon du cote de l'astre
        float bas=exp(-y*5.2);vec3 c=mix(z,h,bas);c+=lu*(exp(-y*8.5)*pow(az,3.)*.55+pow(s,6.)*.16+pow(s,48.)*.38)*(1.-p.x*.45);
        c=mix(c,z*.75,smoothstep(.35,1.,y)*.35);
        // Etoiles et voie lactee
        if(p.y>.01&&d.y>0.){vec3 a=abs(d);vec2 q=d.xz/(d.y+.42)*130.;vec2 i=floor(q);float r=hs(i);vec2 o=fract(q)-.5-(vec2(hs(i+3.),hs(i+7.))-.5)*.7;float e=step(.955,r)*smoothstep(.10,.0,length(o))*(.35+.9*fract(r*97.))*(.7+.3*sin(temps*2.6+r*400.));c+=mix(vec3(.75,.85,1.),vec3(1.,.82,.62),fract(r*31.))*e*p.y*smoothstep(.02,.25,d.y)*.5;
          float vl=exp(-pow(dot(d,normalize(vec3(.62,.35,-.70)))*3.4,2.));c+=vec3(.055,.06,.085)*vl*p.y*(.3+texture2D(br,d.xz/(d.y+.6)*.5).r)*.55;}
        // Lune
        if(p.z>.01){float m=dot(d,soleil);vec3 e=normalize(cross(vec3(0.,1.,0.),soleil)),f=cross(soleil,e);vec2 q=vec2(dot(d,e),dot(d,f))/.021;float r=length(q);if(m>0.&&r<1.05){float t=texture2D(br,q*.32+.2).a*.75+texture2D(br,q*.9).r*.3;float o=smoothstep(1.05,.94,r)*(.55+.75*t);c=mix(c,vec3(1.55,1.75,2.1)*o*(1.-.35*r*r),smoothstep(1.05,.98,r)*p.z);}c+=vec3(.16,.22,.34)*pow(max(m,0.),220.)*p.z*.7;}
        // Nuages en nappe, eclaires par le dessous quand l'astre est bas
        if(d.y>-.01){vec2 q=d.xz/(d.y+.13);vec2 t=vec2(temps*.0011,temps*.0005);float a=nuage(q,t),k=smoothstep(1.-p.x,1.22-p.x*.70,a+.10);
          vec2 l=soleil.xz/max(length(soleil.xz),.2)*.55;float e=nuage(q+l,t),ep=smoothstep(.0,.5,k);float lum=clamp(.55+(a-e)*4.2,.12,1.35);vec3 m=nc*lum*(1.-.35*ep*ep)+lu*(pow(s,5.)*.9*(1.-ep*.75)+pow(az,4.)*exp(-y*4.)*.5)+vec3(.65,.75,1.)*eclair*a*2.4*smoothstep(.2,.8,texture2D(br,q*.05+eclair).a*1.3);
          c=mix(c,m,k*smoothstep(-.01,.10,d.y)*.95);}
        // Dans la tempete, le ciel se noie dans le meme sable que la plaine : plus de montagnes decoupees sur les nuages
        c=mix(c,brumeC+brumeS*(pow(s,8.)*.55+pow(s,2.)*.12),sab*mix(1.,.55,smoothstep(.20,.95,y)));
        c+=astre*smoothstep(.99990,.99996,dot(d,soleil))*22.*(1.-p.z)*(1.-.92*sab)*smoothstep(-.02,.0,d.y);c+=vec3(.42,.5,.7)*eclair*.22;
        c=mix(c,envi>.5?sol:h*.9,smoothstep(0.,-.06,d.y));
        gl_FragColor=vec4(c,1.);}`}));
    this.dome.frustumCulled=false;this.dome.renderOrder=20;scene.add(this.dome);
    this.pm=new T.PMREMGenerator(rendu);this.se=new T.Scene();this.pluieFais();this.sableFais();this.ec=0;this.proch=5;this.t=-1;this.E={};this.vue=0;
  }
  // Melange les ambiances a l'instant t (en vagues). relief : refait les ombres des montagnes et la lumiere d'ambiance
  regler(t,relief=true){
    this.t=t;let i=0;while(i<HEURES.length-2&&t>=HEURES[i+1].t)i++;const a=HEURES[i],b=HEURES[i+1],k=lim((t-a.t)/(b.t-a.t),0,1),q=n=>mix(a[n],b[n],k),c=(n,o)=>o.copy(a[n]).lerp(b[n],k),E=this.E,u=this.u;
    E.az=q2(a.so[0],b.so[0],k);E.el=mix(a.so[1],b.so[1],k);const el=max(E.el,1.2)*PI/180,az=E.az*PI/180;U.soleilDir.value.set(sin(az)*cos(el),sin(el),-cos(az)*cos(el)).normalize();
    for(const n of ['si','vo','nu','et','lune','nuit','pluie','ex','sab'])E[n]=q(n);c('sc',this.so.color);this.so.intensity=E.si;U.soleilC.value.copy(this.so.color).multiplyScalar(E.si*.32);
    c('z',u.z.value);c('h',u.h.value);c('lu',u.lu.value);c('sol',u.sol.value);c('nc',u.nc.value);u.p.value.set(E.nu,E.et,E.lune,E.nuit);u.astre.value.copy(this.so.color).multiplyScalar(E.si>0?1:0);
    c('bc',U.brumeC.value);c('bs',U.brumeS.value);U.brume.value.set(...[0,1,2,3].map(j=>mix(a.br[j],b.br[j],k)*[.30,1,1.1,.19][j]));this.br0=U.brume.value.clone();U.nuit.value=E.nuit;U.pluie.value=E.pluie;U.cielC.value.copy(u.h.value).lerp(u.z.value,.5);
    this.fl.m.visible=E.pluie>.04;this.fl.g.instanceCount=round(9000*E.pluie);this.fl.u.c.value.setRGB(.30,.36,.46);U.sab.value=E.sab;this.fs.m.visible=E.sab>.05;this.fs.g.instanceCount=round(11000*E.sab);this.fs.u.c.value.copy(U.brumeC.value).multiplyScalar(1.5);
    if(relief){this.ambiance();G_OMBRES?.relief()}
  }
  // Pendant le combat : meme changement, mais les gros calculs sont etales sur seize images, et l'ambiance refaite toutes les quatre secondes et demie
  douce(t){this.regler(t,false);G_OMBRES.rk=0;if((this.dA=(this.dA||0)+1)%5===0)this.ambiance()}
  ambiance(){const g=this.u.envi;g.value=1;this.se.add(this.dome);const e=this.pm.fromScene(this.se,.015,1,12000);this.scene.add(this.dome);g.value=0;const v=this.env;this.env=e;this.scene.environment=e.texture;v?.dispose()}
  // Le sable que porte le vent : des filets presque a l'horizontale, autour de la camera
  sableFais(){
    const g=new T.InstancedBufferGeometry(),pl=new T.PlaneGeometry(1,1),n=11000,a=new Float32Array(n*4);g.setAttribute('position',pl.attributes.position);g.setIndex(pl.index);for(let i=0;i<n*4;i++)a[i]=random();g.setAttribute('g',new T.InstancedBufferAttribute(a,4));g.instanceCount=0;const u={temps:U.temps,vent:U.vent,c:{value:new T.Color(1,1,1)},c0:{value:new V3()}};
    const m=new T.Mesh(g,new T.ShaderMaterial({transparent:true,depthWrite:false,uniforms:u,vertexShader:`attribute vec4 g;uniform float temps;uniform vec2 vent;uniform vec3 c0;varying vec2 q;varying float a;
      void main(){vec3 b=vec3(26.,9.,26.);float v=17.+g.w*15.;vec2 d2=normalize(vent);vec3 w=vec3(d2.x*v,-.6+sin(temps*1.7+g.x*40.)*1.1,d2.y*v);vec3 p=mod(g.xyz*b*2.+w*temps-c0,b*2.)-b+c0;p.y+=sin(p.x*.22+temps*1.3)*.7;vec4 m=viewMatrix*vec4(p,1.);vec3 d=normalize((viewMatrix*vec4(w,0.)).xyz),s=normalize(cross(d,normalize(m.xyz)));m.xyz+=s*position.x*(.010+.022*g.y*g.y)+d*position.y*(.35+1.1*g.w);q=position.xy*2.;a=smoothstep(27.,14.,length(p-cameraPosition))*smoothstep(.6,3.,-m.z);gl_Position=projectionMatrix*m;}`,
      fragmentShader:'varying vec2 q;varying float a;uniform vec3 c;void main(){gl_FragColor=vec4(c,(1.-abs(q.x))*(1.-q.y*q.y)*a*.42);}'}));m.frustumCulled=false;m.visible=false;this.fs={m,g,u};
  }
  pluieFais(){
    const g=new T.InstancedBufferGeometry(),pl=new T.PlaneGeometry(1,1),n=9000,a=new Float32Array(n*4);g.setAttribute('position',pl.attributes.position);g.setIndex(pl.index);for(let i=0;i<n*4;i++)a[i]=random();g.setAttribute('g',new T.InstancedBufferAttribute(a,4));g.instanceCount=0;
    const u={temps:U.temps,vent:U.vent,c:{value:new T.Color(1,1,1)},c0:{value:new V3()}};
    const m=new T.Mesh(g,new T.ShaderMaterial({transparent:true,depthWrite:false,blending:T.AdditiveBlending,uniforms:u,vertexShader:`attribute vec4 g;uniform float temps;uniform vec2 vent;uniform vec3 c0;varying vec2 q;varying float a;
      void main(){vec3 b=vec3(24.,17.,24.);float v=26.+g.w*9.;vec3 w=vec3(vent.x*7.,-v,vent.y*7.);vec3 p=mod(g.xyz*b*2.+w*temps-c0,b*2.)-b+c0;vec4 m=viewMatrix*vec4(p,1.);vec3 d=normalize((viewMatrix*vec4(w,0.)).xyz),s=normalize(cross(d,normalize(m.xyz)));m.xyz+=s*position.x*.012+d*position.y*(.55+.5*g.w);q=position.xy*2.;a=smoothstep(26.,12.,length(p-cameraPosition))*smoothstep(.5,2.5,-m.z);gl_Position=projectionMatrix*m;}`,
      fragmentShader:'varying vec2 q;varying float a;uniform vec3 c;void main(){gl_FragColor=vec4(c*(1.-abs(q.x))*(1.-abs(q.y))*a*.5,1.);}'}));
    m.frustumCulled=false;m.visible=false;this.fl={m,g,u};
  }
  maj(dt,cam){
    U.oeil.value.copy(cam.position);this.dome.position.copy(cam.position);this.fl.u.c0.value.copy(cam.position);this.fs.u.c0.value.copy(cam.position);
    this.so.position.copy(U.soleilDir.value).multiplyScalar(100);this.so.target.position.set(0,0,0);
    if(this.E.pluie>.5){this.proch-=dt;if(this.proch<0){this.proch=hasard(4,15);this.ec=1;this.foudre?.()}}
    this.ec*=exp(-dt*5);const q=this.ec>.02?this.ec*(.55+.45*sin(U.temps.value*68)):0;this.u.eclair.value=max(0,q);this.scene.environmentIntensity=1;this.eclat=q;
  }
}
const q2=(a,b,k)=>{let d=((b-a+540)%360)-180;return a+d*k};
let G_OMBRES=null;

// ===== 35-rendu.js
// L'image : rendu en haute dynamique, occlusion, rais de lumiere, fumees douces, halo, adaptation de l'oeil, etalonnage.
class Rendu{
  constructor(toile){
    const r=this.r=new T.WebGLRenderer({canvas:toile,antialias:false,powerPreference:'high-performance',stencil:false,depth:false});
    if(!r.capabilities.isWebGL2)throw Error('WebGL 2 absent');toile.addEventListener('webglcontextlost',e=>{e.preventDefault();if(G_P?.etat==='jeu')G_P.etat='pause';$('charge').hidden=false;$('chargeT').textContent='La carte graphique a été interrompue. Recharge la page pour relancer le jeu.'});
    // smoothstep avec des bornes inversees n'est pas garanti par la norme : toutes les nuances passent par une version definie partout
    {const gl=r.getContext(),so=gl.shaderSource.bind(gl),D='\n'+['float','vec2','vec3','vec4'].map(t=>`${t} lisse_(float a,float b,${t} x){${t} t=clamp((x-a)/(b-a),0.,1.);return t*t*(3.-2.*t);}`+(t==='float'?'':`${t} lisse_(${t} a,${t} b,${t} x){${t} t=clamp((x-a)/(b-a),0.,1.);return t*t*(3.-2.*t);}`)).join('')+'\n';gl.shaderSource=(s,t)=>so(s,/\bsmoothstep\s*\(/.test(t)&&t.includes('precision highp int;')?t.replace(/\bsmoothstep\s*\(/g,'lisse_(').replace('precision highp int;',m=>m+D):t)}
    r.shadowMap.enabled=false;r.toneMapping=T.NoToneMapping;r.outputColorSpace=T.LinearSRGBColorSpace;r.info.autoReset=false;r.autoClear=true;this.ech=1;this.echMax=1;this.msaa=4;
    this.scene=new T.Scene();this.fx=new T.Scene();this.cam=new T.PerspectiveCamera(66,1,.2,14000);this.scene.add(this.cam);this.vp=new T.Matrix4();this.vpA=new T.Matrix4();this.ivp=new T.Matrix4();
    const Z='uniform sampler2D tP;uniform vec4 pj;float prof(vec2 v){float d=texture(tP,v).r*2.-1.;return pj.w/(d+pj.z);}vec3 vue(vec2 v,float z){return vec3((v*2.-1.)*pj.xy*z,-z);}\n';
    this.zu={tP:{value:null},pj:{value:new T.Vector4()}};
    // Occlusion a l'echelle de l'ecran : creux entre les pattes, contact avec le sol
    this.oc=new Passe(Z+`uniform vec2 px;uniform float g0;float h(vec2 p){return fract(52.9829189*fract(dot(p,vec2(.06711056,.00583715))));}
      void main(){float z=prof(vUv);if(z>260.){S=vec4(1.,z,0.,1.);return;}vec3 P=vue(vUv,z);
        float zl=prof(vUv-vec2(px.x,0.)),zr=prof(vUv+vec2(px.x,0.)),zb=prof(vUv-vec2(0.,px.y)),zt=prof(vUv+vec2(0.,px.y));
        vec3 dx=abs(zl-z)<abs(zr-z)?P-vue(vUv-vec2(px.x,0.),zl):vue(vUv+vec2(px.x,0.),zr)-P,dy=abs(zb-z)<abs(zt-z)?P-vue(vUv-vec2(0.,px.y),zb):vue(vUv+vec2(0.,px.y),zt)-P;vec3 N=normalize(cross(dx,dy));
        float a=h(gl_FragCoord.xy)*6.2832,o=0.,R=mix(.75,3.,smoothstep(8.,90.,z)),rp=min(R/(z*pj.y),.16);
        for(int i=0;i<14;i++){float f=(float(i)+.5)/14.,t=a+float(i)*2.39996;vec2 q=vUv+vec2(cos(t)*pj.y/pj.x,sin(t))*sqrt(f)*rp*.5;float zq=prof(q);vec3 v=vue(q,zq)-P;float d=dot(v,v);o+=max(0.,dot(v,N)-.012*z*.12-.02)/(d+.02*R)*step(d,R*R*2.2);}
        S=vec4(clamp(1.-o*R*.155,0.,1.),z,0.,1.);}`,{...this.zu,px:{value:new T.Vector2()}});
    const flou=v=>`uniform sampler2D t;uniform vec2 d;void main(){vec4 c=texture(t,vUv);float w=1.;vec4 s=c;float z=c.${v};for(int i=-3;i<=3;i++){if(i==0)continue;vec4 q=texture(t,vUv+d*float(i));float k=exp(-float(i*i)*.11)*exp(-abs(q.${v}-z)/(.03*z+.05)*1.2);s+=q*k;w+=k;}s/=w;s.${v}=z;S=s;}`;
    this.fo=new Passe(flou('g'),{t:{value:null},d:{value:new T.Vector2()}});
    // Rais de lumiere : on marche dans l'air de la camera jusqu'a la surface, en demandant a chaque pas si le soleil passe
    this.vo=new Passe(GLSL_BASE+GLSL_OMBRE+Z+`uniform mat4 ivp;uniform float dens;uniform vec4 phP,phD,fvP,fvD;uniform vec3 phC,fvC;uniform vec4 lP[4];uniform vec3 lC[4];
      float air(vec3 p){float h=exp(-max(p.y-brume.y,-6.)/brume.z);float n=texture(tBruit,p.xz*.0085+vent*temps*.006+p.y*.009).r,m=texture(tBruit,p.xz*.031-vent*temps*.013+p.y*.02).g;return h*(.35+1.6*smoothstep(.30,.80,n*.7+m*.3));}
      void main(){float z=min(prof(vUv),2000.);vec4 w=ivp*vec4(vUv*2.-1.,1.,1.);vec3 d=normalize(w.xyz/w.w-cameraPosition);float c=max(dot(d,normalize((ivp*vec4(0.,0.,1.,1.)).xyz/(ivp*vec4(0.,0.,1.,1.)).w-cameraPosition)),.2),L=min(z/c,150.);
        float mu=dot(d,soleilDir),g=.58,ph=(1.-g*g)/pow(1.+g*g-2.*g*mu,1.5)*.0796+.05;const int N=26;float a=grain(gl_FragCoord.xy),T0=1.;vec3 s=vec3(0.);
        for(int i=0;i<N;i++){float f=(float(i)+a)/float(N),t=L*f*f*(.25+.75*f),dt=L/float(N)*(.5*f+2.25*f*f+.06);vec3 p=cameraPosition+d*t;float k=dens*air(p)*brume.x*dt;
          vec4 q=mO0*vec4(p,1.);float b=max(abs(q.x-.5),abs(q.y-.5)),o=soleilEn(p);if(b<.49)o*=texture(tO0,q.xyz);else{q=mO1*vec4(p,1.);b=max(abs(q.x-.5),abs(q.y-.5));if(b<.49)o*=texture(tO1,q.xyz);}
          vec3 l=soleilC*ph*3.4*o+cielC*.12;
          if(phP.w>0.){vec3 v=p-phP.xyz;float e=length(v);v/=e;float x=abs(dot(v,phD.xyz));l+=phC*smoothstep(phD.w,1.,x)*(phP.w/(e*e*.010+6.));}
          for(int j=0;j<4;j++){if(lP[j].w<=0.)continue;vec3 v=lP[j].xyz-p;l+=lC[j]*lP[j].w/(dot(v,v)+3.)*.10;}
          s+=T0*k*l;T0*=exp(-k*.35);}
        // Faisceau du phare : au plus pres entre le regard et l'axe du projecteur, sans echantillonner
        if(fvP.w>0.){float zl=prof(vUv)/c;vec3 w0=cameraPosition-fvP.xyz;float b=dot(d,fvD.xyz),dd=dot(d,w0),e=dot(fvD.xyz,w0),de=max(1.-b*b,.0012),sc=clamp((e-b*dd)/de,0.,520.);vec3 pb=fvP.xyz+fvD.xyz*sc;float tc=max(dot(pb-cameraPosition,d),0.);vec3 pr=cameraPosition+d*tc;float r=distance(pb,pr),R=.55+sc*fvD.w,vi=smoothstep(-R,R,zl-tc),n=texture(tBruit,pr.xz*.021+vent*temps*.010+pr.y*.03).r;
          s+=fvC*fvP.w*exp(-r*r/(R*R)*1.6)*R/sqrt(de)/(R*R+1.2)*vi*exp(-sc*.0045)*(.45+1.1*n)*(.35+dens*.4);}
        S=vec4(s,z);}`,{...U,...this.zu,ivp:{value:this.ivp},dens:{value:1},phP:{value:new T.Vector4()},phD:{value:new T.Vector4(1,0,0,.985)},phC:{value:new T.Color(1,1,1)},fvP:{value:new T.Vector4(0,0,0,0)},fvD:{value:new T.Vector4(0,0,-1,.055)},fvC:{value:new T.Color(1,.95,.82)},lP:{value:[0,1,2,3].map(()=>new T.Vector4())},lC:{value:[0,1,2,3].map(()=>new T.Color())}});
    this.fv=new Passe(flou('a'),{t:{value:null},d:{value:new T.Vector2()}});
    this.co=new Passe(Z+`uniform sampler2D tC,tA,tV;uniform vec2 pd;uniform float fa;
      void main(){float z=prof(vUv);vec3 c=texture(tC,vUv).rgb;vec4 v=vec4(0.);float a=0.,w=0.;for(int i=0;i<4;i++){vec2 q=vUv+vec2(i%2==0?-.5:.5,i<2?-.5:.5)*pd;vec2 o=texture(tA,q).rg;vec4 s=texture(tV,q);float k=1./(.02+abs(o.g-z)/max(z,.1));a+=o.r*k;v+=s*k;w+=k;}a/=w;v/=w;
        float l=max(c.r,max(c.g,c.b));c*=mix(1.,a,fa*(1.-smoothstep(.8,4.,l))*smoothstep(260.,120.,z));S=vec4(c+v.rgb,1.);}`,{...this.zu,tC:{value:null},tA:{value:null},tV:{value:null},pd:{value:new T.Vector2()},fa:{value:.92}});
    this.seuil=new Passe(`uniform sampler2D t;uniform vec2 p;uniform float ex;vec3 k(vec2 o){vec3 c=texture(t,vUv+o*p).rgb*ex;c=c.r+c.g+c.b<1e4?min(max(c,0.),vec3(40.)):vec3(0.);return c/(1.+max(c.r,max(c.g,c.b))*.06);}
      void main(){vec3 c=(k(vec2(-1,-1))+k(vec2(1,-1))+k(vec2(-1,1))+k(vec2(1,1)))*.25;float l=max(c.r,max(c.g,c.b));S=vec4(c*mix(.06,1.,smoothstep(.9,2.6,l)),1.);}`,{t:{value:null},p:{value:new T.Vector2()},ex:{value:1}});
    this.bas=new Passe(`uniform sampler2D t;uniform vec2 p;void main(){vec3 s=texture(t,vUv).rgb*.25;for(int i=0;i<4;i++){vec2 o=vec2(i<2?-1.:1.,i==0||i==2?-1.:1.);s+=texture(t,vUv+o*p).rgb*.125+texture(t,vUv+o*p*2.*vec2(i<2?1.:0.,i<2?0.:1.)).rgb*.0625;}S=vec4(s,1.);}`,{t:{value:null},p:{value:new T.Vector2()}});
    this.hau=new Passe(`uniform sampler2D t,b;uniform vec2 p;uniform float k;void main(){vec3 s=texture(t,vUv).rgb*4.;s+=(texture(t,vUv+vec2(p.x,0.)).rgb+texture(t,vUv-vec2(p.x,0.)).rgb+texture(t,vUv+vec2(0.,p.y)).rgb+texture(t,vUv-vec2(0.,p.y)).rgb)*2.;s+=texture(t,vUv+p).rgb+texture(t,vUv-p).rgb+texture(t,vUv+vec2(p.x,-p.y)).rgb+texture(t,vUv+vec2(-p.x,p.y)).rgb;S=vec4(texture(b,vUv).rgb+s/16.*k,1.);}`,{t:{value:null},b:{value:null},p:{value:new T.Vector2()},k:{value:.92}});
    // L'oeil s'habitue : une valeur moyenne, lissee dans le temps
    this.oe=new Passe(`uniform sampler2D t,a;uniform float k;void main(){float s=0.,w=0.;for(int j=0;j<8;j++)for(int i=0;i<8;i++){vec2 q=(vec2(i,j)+.5)/8.;float p=1.-.6*length(q-.5);s+=log(max(1e-4,dot(texture(t,q).rgb,vec3(.3,.6,.1))))*p;w+=p;}float v=exp(s/w),u=texture(a,vec2(.5)).r;S=vec4(u<=0.||u!=u?v:mix(u,v,k),0.,0.,1.);}`,{t:{value:null},a:{value:null},k:{value:.05}});
    this.fin=new Passe(Z+`uniform sampler2D t,b,tE,br,tP2;uniform vec3 ton,so,rec;uniform vec4 e;uniform vec2 px;uniform float temps,degat,flash,rai,gris,exv,adapt,pluieE,voile,suc,noir;uniform mat4 vpA,ivp;uniform float mv;
      vec3 aces(vec3 x){x=mat3(.59719,.076,.0284,.35458,.90834,.13383,.04823,.01566,.83777)*x;vec3 a=x*(x+.0245786)-.000090537,c=x*(.983729*x+.4329510)+.238081;return clamp(mat3(1.60475,-.10208,-.00327,-.53108,1.10813,-.07276,-.07367,-.00605,1.07602)*(a/c),0.,1.);}
      float h(vec2 p){return fract(sin(dot(p,vec2(12.9898,78.233))+temps*13.7)*43758.5453);}
      void main(){vec2 v=vUv,q=v-.5;float r=dot(q,q);
        // Eau et sucs sur la visiere : la goutte deforme ce qu'on voit
        vec2 def=vec2(0.);float ta=0.,ep=0.;if(pluieE+suc>.01){vec2 g=v*vec2(px.y/px.x,1.);float n=texture(br,g*.55+vec2(0.,temps*.012)).b,m=texture(br,g*.9+3.1).r;float go=smoothstep(.17,.05,n)*step(.52,m)*pluieE;def+=(vec2(dFdx(n),dFdy(n)))*go*.9;
          float s=texture(br,g*.95+.7).a*.78+texture(br,g*vec2(2.6,1.5)+vec2(.2,temps*.006)).a*.22,k=.86-suc*.24;s+=r*.42;ta=smoothstep(k,k+.035,s)*step(.01,suc);ep=smoothstep(k,k+.16,s);def-=q*ep*step(.01,suc)*.10;}
        v+=clamp(def,-.05,.05);vec2 o=q*r*e.y;
        vec3 c=vec3(texture(t,v+o).r,texture(t,v).g,texture(t,v-o).b);float z=prof(vUv);
        // Flou de mouvement de la camera, hors du heros
        if(mv>.01){vec4 w=ivp*vec4(vUv*2.-1.,texture(tP,vUv).r*2.-1.,1.);w/=w.w;vec4 a=vpA*w;vec2 u=(vUv-(a.xy/a.w*.5+.5))*mv*smoothstep(4.5,9.,z);float l=length(u);if(l>.0008){u*=min(1.,.028/l);vec3 s=c;float j=h(vUv*77.)-.5;for(int i=1;i<7;i++)s+=texture(t,v+u*((float(i)+j)/6.-.5)).rgb;c=s/7.;}}
        vec3 n=texture(t,v+vec2(px.x,0.)).rgb+texture(t,v-vec2(px.x,0.)).rgb+texture(t,v+vec2(0.,px.y)).rgb+texture(t,v-vec2(0.,px.y)).rgb,d=c-n*.25;float lc=max(.05,dot(c,vec3(.33)));c=max(vec3(0.),c+clamp(d,-lc*.35,lc*.35)*.42);
        float E=texture(tE,vec2(.5)).r,ex=e.x*mix(1.,clamp(.30/max(E*e.x,.012),.42,2.6),adapt)*exv;
        vec3 bl=texture(b,v).rgb;c=c*ex+bl*e.z;
        if(rai>.01){vec2 s=(so.xy-vUv)/26.;vec2 p=vUv+s*h(vUv*91.);vec3 a=vec3(0.);float w=1.;for(int i=0;i<24;i++){a+=max(vec3(0.),texture(b,p).rgb)*w;p+=s;w*=.94;}c+=a*rai*.007;}
        c*=ton;c+=flash*vec3(1.,.93,.82);
        {float bo=ta*(1.-smoothstep(.0,.5,ep)),l0=dot(c,vec3(.3,.6,.1));c=mix(c,c*mix(vec3(.80,.86,.30),vec3(.30,.34,.05),ep)+vec3(.020,.024,.002)*(.4+l0),ta*.9);c+=bo*bo*vec3(.10,.12,.05)*(.25+l0);}
        c=aces(c*1.12);float l=dot(c,vec3(.25,.65,.1));
        // Etalonnage : ombres froides, hautes lumieres chaudes, contraste de film
        c=mix(c,c*c*(3.-2.*c),.22);c+=(vec3(-.010,.0,.016)*(1.-l)*(1.-l)+vec3(.014,.004,-.012)*l)*e.w;c=mix(vec3(l),c,1.06-gris*.9);
        c*=1.-smoothstep(.12,.66,r)*(.46+voile*.5);c=mix(c,vec3(.36,.012,.008)*(l+.18),degat*smoothstep(.04,.40,r+.05*sin(temps*7.)));c*=1.-noir;
        c=mix(12.92*c,1.055*pow(max(c,vec3(1e-5)),vec3(1./2.4))-.055,step(.0031308,c));c+=(h(vUv*431.)-.5)*(.020+.012*(1.-l));S=vec4(c,1.);}`,
      {...this.zu,t:{value:null},b:{value:null},tE:{value:null},tP2:{value:null},br:U.tBruit,ton:{value:new V3(1,1,1)},rec:{value:new V3()},so:{value:new V3()},e:{value:new T.Vector4(1,.0042,.055,1)},px:{value:new T.Vector2()},temps:U.temps,degat:{value:0},flash:{value:0},rai:{value:0},gris:{value:0},exv:{value:1},adapt:{value:.75},pluieE:{value:0},voile:{value:0},suc:{value:0},noir:{value:0},vpA:{value:this.vpA},ivp:{value:this.ivp},mv:{value:.45}});
    this.E=[0,1].map(()=>new T.WebGLRenderTarget(1,1,{type:T.FloatType,format:T.RedFormat,depthBuffer:false,minFilter:T.NearestFilter,magFilter:T.NearestFilter}));this.taille();
  }
  taille(){
    const l=innerWidth,h=innerHeight,d=min(devicePixelRatio,1.5)*this.ech,w=max(2,round(l*d)),v=max(2,round(h*d));this.r.setPixelRatio(1);this.r.setSize(w,v,false);this.l=w;this.h=v;this.cam.aspect=l/h;this.cam.updateProjectionMatrix();
    for(const t of [this.A,this.B,this.o1,this.o2,this.v1,this.v2,...(this.nv||[]).flatMap(n=>[n.a,n.b])])t?.dispose();const H=T.HalfFloatType,n={type:H,depthBuffer:false};
    this.A=new T.WebGLRenderTarget(w,v,{type:H,samples:this.msaa,depthTexture:new T.DepthTexture(w,v,T.UnsignedIntType)});this.B=new T.WebGLRenderTarget(w,v,n);
    const w2=max(2,w>>1),v2=max(2,v>>1);this.o1=new T.WebGLRenderTarget(w2,v2,{...n,format:T.RGFormat});this.o2=this.o1.clone();this.v1=new T.WebGLRenderTarget(w2,v2,n);this.v2=this.v1.clone();
    this.nv=[];let a=w,b=v;for(let i=0;i<7;i++){a=max(2,a>>1);b=max(2,b>>1);this.nv.push({a:new T.WebGLRenderTarget(a,b,n),b:new T.WebGLRenderTarget(a,b,n),w:a,h:b})}
  }
  image(dt=.016){
    const r=this.r,c=this.cam,P=c.projectionMatrix.elements;r.info.reset();c.updateMatrixWorld();this.vpA.copy(this.vp);this.vp.multiplyMatrices(c.projectionMatrix,c.matrixWorldInverse);this.ivp.copy(this.vp).invert();if(!this.fait){this.vpA.copy(this.vp);this.fait=true}
    G_OMBRES.bande();G_OMBRES.cadrer(c);G_OMBRES.rendre();this.zu.tP.value=this.A.depthTexture;this.zu.pj.value.set(1/P[0],1/P[5],P[10],P[14]);
    r.setRenderTarget(this.A);r.clear(true,true,false);r.render(this.scene,c);this.appels=r.info.render.calls;this.tri=r.info.render.triangles;
    const o=this.oc.u;o.px.value.set(2/this.l,2/this.h);this.oc.vers(r,this.o1);const f=this.fo.u;f.t.value=this.o1.texture;f.d.value.set(2/this.l,0);this.fo.vers(r,this.o2);f.t.value=this.o2.texture;f.d.value.set(0,2/this.h);this.fo.vers(r,this.o1);
    // La camera des passes plein ecran n'est pas celle du jeu : les passes en volume recoivent sa position
    this.vo.m.uniforms.oeil.value.copy(c.position);camPlate.position.copy(c.position);camPlate.position.z=c.position.z;camPlate.updateMatrixWorld();this.vo.s.position.copy(c.position);this.vo.vers(r,this.v1);
    const g=this.fv.u;g.t.value=this.v1.texture;g.d.value.set(2.2/this.l,0);this.fv.vers(r,this.v2);g.t.value=this.v2.texture;g.d.value.set(0,2.2/this.h);this.fv.vers(r,this.v1);camPlate.position.set(0,0,0);camPlate.updateMatrixWorld();
    const k=this.co.u;k.tC.value=this.A.texture;k.tA.value=this.o1.texture;k.tV.value=this.v1.texture;k.pd.value.set(2/this.l,2/this.h);this.co.vers(r,this.B);
    r.autoClear=false;r.setRenderTarget(this.B);r.render(this.fx,c);r.autoClear=true;
    const n=this.nv,s=this.seuil.u,u=this.fin.u;s.t.value=this.B.texture;s.p.value.set(1/this.l,1/this.h);s.ex.value=u.e.value.x;this.seuil.vers(r,n[0].a);
    for(let i=1;i<7;i++){const q=this.bas.u;q.t.value=n[i-1].a.texture;q.p.value.set(1/n[i-1].w,1/n[i-1].h);this.bas.vers(r,n[i].a)}
    let t=n[6].a.texture;for(let i=5;i>=0;i--){const q=this.hau.u;q.t.value=t;q.b.value=n[i].a.texture;q.p.value.set(1/n[i+1].w,1/n[i+1].h);this.hau.vers(r,n[i].b);t=n[i].b.texture}
    const E=this.oe.u;E.t.value=this.B.texture;E.a.value=this.E[0].texture;E.k.value=vers(1.6,dt);this.oe.vers(r,this.E[1]);this.E.reverse();
    u.t.value=this.B.texture;u.b.value=t;u.tE.value=this.E[0].texture;u.px.value.set(1/this.l,1/this.h);const p=T1.copy(c.position).addScaledVector(U.soleilDir.value,1000).project(c),dv=T2.set(0,0,-1).applyQuaternion(c.quaternion).dot(U.soleilDir.value);
    u.so.value.set(p.x*.5+.5,p.y*.5+.5,0);u.rai.value=dv>0?doux((dv-.1)/.6)*(this.raiF??1)*lim(1.6-hypot(p.x,p.y)*.7,0,1):0;this.fin.vers(r,null);
  }
}

// ===== 40-lots.js
// Affichage par lots : pieces rigides (fort, debris, douilles) et acteurs articules (heros, tourelles, armes).
const GLSL_Q=`vec3 tq(vec4 q,vec3 v){return v+2.*cross(q.xyz,cross(q.xyz,v)+q.w*v);}vec3 tqi(vec4 q,vec3 v){return tq(vec4(-q.xyz,q.w),v);}`;
// Lecture commune des textures d'un modele : couleur, metal ou lueur, relief, occlusion, rugosite
const GLSL_TEX=`
#ifdef LOIN
in vec4 vCol;in float vLu;
#else
in vec2 vUvT;uniform sampler2D tA,tB;
#endif
`,GLSL_LIRE=`
#ifdef LOIN
alb=pow(max(vCol.rgb,vec3(0.)),vec3(2.2));met=clamp(vCol.a,0.,1.);rug=.62;float lueur=vLu;
#else
vec4 c1=texture(tA,vUvT),c2=texture(tB,vUvT);alb=pow(c1.rgb,vec3(2.2));float lueur=max(0.,c1.a*2.-1.);met=c1.a>.5?0.:c1.a*2.;ao=c2.b;rug=c2.a;
NN=relTan(Ng,vMonde,vUvT,c2.rg);
#endif
`,GLSL_SUC=`vec3 suc(float f){return mix(vec3(.045,.044,.013),vec3(.30,.31,.050),f);}`;
const attrs=(g,L)=>{g.setIndex(L.index);for(const [k,a] of Object.entries(L.a))g.setAttribute(k,a);return g};
class LotBase{
  constructor(L,places,n,noms){this.g=attrs(new T.InstancedBufferGeometry(),L);this.n=n;this.t=new Float32Array(places*n);this.b=new T.InstancedInterleavedBuffer(this.t,n,1);this.b.setUsage(T.DynamicDrawUsage);this.noms=noms;noms.forEach((k,i)=>this.g.setAttribute(k,new T.InterleavedBufferAttribute(this.b,4,i*4)));this.places=places;this.k=0;this.g.instanceCount=0;this.ms=[]}
  monter(scene,mat,ombres,pro,casc=3,ordre=0){if(mat){const m=new T.Mesh(this.g,mat);m.frustumCulled=false;m.visible=false;m.renderOrder=ordre;scene.add(m);this.ms.push(m)}if(pro){const o=new T.Mesh(this.g,pro);o.frustumCulled=false;o.cascades=casc;o.actif=false;ombres.scene.add(o);this.o=o}return this}
  debut(){this.k=0}
  // Un lot plein double de taille : jamais une piece ne disparait faute de place
  agrandir(){if(this.places>4e3)return false;const t=new Float32Array(this.t.length*2);t.set(this.t);this.t=t;this.places*=2;this.b=new T.InstancedInterleavedBuffer(t,this.n,1);this.b.setUsage(T.DynamicDrawUsage);this.noms.forEach((k,i)=>this.g.setAttribute(k,new T.InterleavedBufferAttribute(this.b,4,i*4)));this.g._maxInstanceCount=undefined;return true}
  fin(){const k=this.k;for(const m of this.ms)m.visible=k>0;if(this.o)this.o.actif=k>0;this.g.instanceCount=k;if(!k)return;this.b.clearUpdateRanges();this.b.addUpdateRange(0,k*this.n);this.b.needsUpdate=true}
}
// ---------- Pieces rigides. Un masque de vingt-quatre bits dit quels morceaux restent ; un morceau seul tourne autour de son centre
const VS_PIECE=GLSL_Q+`
in vec4 iA,iB,iC,iD;in vec4 aX;out vec4 vC;out vec3 vL;
#ifdef LOIN
in vec4 couleur,lueurS;out vec4 vCol;out float vLu;
#else
in vec2 uvT;out vec2 vUvT;
#endif
`,VP_PIECE=`{int k=int(aX.x+.5);bool vu=iC.w<-.5?k>23||((int(iC.x)>>k)&1)==1:k==int(iC.w+.5);vec3 p=position-(iC.w<-.5?vec3(0.):iD.xyz);vL=position;gN=normalize(tq(iB,normal));gP=vu?tq(iB,p*iA.w)+iA.xyz:iA.xyz;vC=vec4(iC.y,iC.z,iD.w,iC.w);
#ifdef LOIN
vCol=couleur;vLu=lueurS.x;
#else
vUvT=uvT;
#endif
}`;
const MATP=new Map();
function matPiece(m,loin){
  const c=m.nom+loin;if(MATP.has(c))return MATP.get(c);
  const roc=!loin&&/^(rocher|paroi|tunnel|eboulis|souche)/.test(m.nom);
  const r=matiere({nom:'piece'+loin,def:{...(loin?{LOIN:1}:{}),...(roc?{ROC:/^paroi/.test(m.nom)?'5.2':'3.1'}:{})},u:loin?{}:{tA:{value:m.tA},tB:{value:m.tB},...(roc?{tArg:{value:argile(G_R.r)}}:{})},vs:VS_PIECE,vp:VP_PIECE,fs:GLSL_REL+GLSL_TEX+GLSL_SUC+'in vec4 vC;in vec3 vL;\n#ifdef ROC\nuniform sampler2D tArg;\n#endif\n',
    fm:GLSL_LIRE+`
#ifdef ROC
      // De pres, le grain de la roche du sol, projete sur trois axes : fissures et cassures fines
      {vec3 q=pow(abs(Ng),vec3(4.));q/=q.x+q.y+q.z;vec3 u=vMonde/(ROC*1.9);vec4 a=texture(tArg,u.zy)*q.x+texture(tArg,u.xz)*q.y+texture(tArg,u.xy)*q.z;float f=smoothstep(.10,.55,a.r);vec2 d=a.ba*2.-1.;
        float s=texture(tBruit,vec2(vMonde.y*.021+.2,.371)).r;alb=mix(alb*.55,mix(vec3(.205,.150,.108),vec3(.400,.335,.252),smoothstep(.3,.7,s*.6+a.g*.4)),.62)*mix(.26,1.,f);ao*=mix(.45,1.,f);rug=mix(rug,.9,.6);NN=normalize(NN+vec3(d.x*abs(Ng.z)+d.y*.2,d.y*.7,d.x*abs(Ng.x)+d.y*.2*abs(Ng.y))*.9);}
#endif
      float di=distance(vMonde,cameraPosition);vec3 q=vL*1.7+vC.y*17.;float n=texture(tBruit,q.xy*.21+q.z*.17).r,n2=texture(tBruit,q.zy*.63+q.x*.3).g;
      // Impacts, suie et poussiere croissent avec les degats
      float dg=vC.x,su=smoothstep(.78-.55*dg,.95-.45*dg,n*.7+n2*.3)*step(.01,dg);alb=mix(alb,alb*.22+vec3(.012,.011,.010),su*.8);rug=mix(rug,.93,su*.7);
      // Terre au pied, pluie qui coule
      float bas=smoothstep(.9,.0,vMonde.y-haut(vMonde.xz)+(n-.5)*.5);alb=mix(alb,vec3(.12,.095,.065),bas*.45*(1.-met*.5));
      rug*=1.-.5*pluie*(.35+.65*max(NN.y,0.));alb*=1.-.30*pluie*(1.-met);
      lum=alb*lueur*vC.z*(.92+.08*sin(temps*3.1+vC.y*40.));`});
  MATP.set(c,r);return r;
}
class LotPiece extends LotBase{
  constructor(scene,ombres,nom,l,places,o={}){const m=M[nom],L=m.lods[min(l,m.lods.length-1)];super(L,places,16,['iA','iB','iC','iD']);const r=matPiece(m,!!L.a.couleur);this.monter(scene,r.m,ombres,o.ombre===false?null:r.pro,o.casc??3);this.l=l}
  // position, echelle, rotation, masque, degats, graine, morceau seul (-1 : tous), centre du morceau, lueur
  ajoute(x,y,z,e,qx,qy,qz,qw,masque=16777215,dg=0,gr=0,seul=-1,cx=0,cy=0,cz=0,lu=1){if(this.k>=this.places&&!this.agrandir())return;const t=this.t,o=this.k++*16;t[o]=x;t[o+1]=y;t[o+2]=z;t[o+3]=e;t[o+4]=qx;t[o+5]=qy;t[o+6]=qz;t[o+7]=qw;t[o+8]=masque;t[o+9]=dg;t[o+10]=gr;t[o+11]=seul;t[o+12]=cx;t[o+13]=cy;t[o+14]=cz;t[o+15]=lu}
}

// ---------- Acteurs : os calcules par le jeu et ranges dans une texture, une ligne par acteur
const ACT_L=32,ACT_N=280,osActeurs=new Float32Array(ACT_L*3*ACT_N*4),tActeurs=new T.DataTexture(osActeurs,ACT_L*3,ACT_N,T.RGBAFormat,T.FloatType);tActeurs.needsUpdate=true;let ligneLibre=0;
const VS_ACT=GLSL_Q+`
in vec4 iA,iB,iC,iD;in vec4 aX;uniform highp sampler2D tOs;out vec4 vC,vD;out vec3 vL;flat out int vK;
#ifdef SOUPLE
in vec4 joints,poidsO;
#endif
#ifdef LOIN
in vec4 couleur,lueurS;out vec4 vCol;out float vLu;
#else
in vec2 uvT;out vec2 vUvT;
#endif
void os(int j,float w,inout vec4 a,inout vec4 b,inout vec4 c){int y=int(iC.x+.5),x=j*3;a+=w*texelFetch(tOs,ivec2(x,y),0);b+=w*texelFetch(tOs,ivec2(x+1,y),0);c+=w*texelFetch(tOs,ivec2(x+2,y),0);}
`,VP_ACT=`{vec4 a=vec4(0.),b=a,c=a;
#ifdef SOUPLE
for(int i=0;i<4;i++)if(poidsO[i]>.003)os(int(joints[i]+.5),poidsO[i],a,b,c);
#else
os(int(aX.z+.5),1.,a,b,c);
#endif
vec4 h=vec4(position,1.);vec3 p=vec3(dot(a,h),dot(b,h),dot(c,h)),n=vec3(dot(a.xyz,normal),dot(b.xyz,normal),dot(c.xyz,normal));vL=position;vK=int(aX.x+.5);vC=iC;vD=iD;gP=tq(iB,p*iA.w)+iA.xyz;gN=normalize(tq(iB,n));
#ifdef LOIN
vCol=couleur;vLu=lueurS.x;
#else
vUvT=uvT;
#endif
}`;
const MATA=new Map();
function matActeur(m,L,genre){
  const loin=!!L.a.couleur,souple=!!L.a.joints,c=[m.nom,loin,souple,genre].join();if(MATA.has(c))return MATA.get(c);
  const r=matiere({nom:'acteur'+genre,def:{...(loin?{LOIN:1}:{}),...(souple?{SOUPLE:1}:{}),...(m.nom==='planeur'?{AILE:1}:{})},u:{tOs:{value:tActeurs},...(loin?{}:{tA:{value:m.tA},tB:{value:m.tB}})},vs:VS_ACT,vp:VP_ACT,fs:GLSL_REL+GLSL_TEX+GLSL_SUC+'in vec4 vC,vD;in vec3 vL;flat in int vK;uniform mat4 mNul;',
    fm:GLSL_LIRE+`
      vec3 q=vL*2.6;float n=texture(tBruit,q.xy*.27+q.z*.21).r,n2=texture(tBruit,q.zy*.9+q.x*.4).g;
      ao=max(ao,.14);`+(/^(bete|baudet|arme)$/.test(genre)?'':GLSL_TEINTE)+(genre==='heros'?`
      // Vie dans le dos : cinq segments, celui qui se vide palpite. vC.y : vie en segments. vC.z : sucs. vC.w : suie. vD : tuyeres, alerte, lampe, humidite
      if(vK>=1&&vK<=5){float s=float(vK),f=clamp(vC.y-(s-1.),0.,1.);vec3 k=vC.y<1.05?vec3(1.,.10,.05):vC.y<2.05?vec3(1.,.42,.06):vec3(.16,.86,1.);float pu=vC.y<2.05?.65+.35*sin(temps*(vC.y<1.05?11.:6.)):1.;lum=k*(f>.02?(.5+2.6*f)*pu:.02)*lueur;alb*=.2;}
      else if(vK==6)lum=vec3(.35,.75,1.6)*vD.x*7.*lueur;else if(vK==7)lum=vec3(1.,.93,.80)*vD.z*3.*lueur;else lum=alb*lueur*1.5;
      float gu=texture(tBruit,vL.xy*1.15+vL.z*.8).a*.72+texture(tBruit,vL.zy*2.2+vL.x*1.4).a*.28,k0=.80-vC.z*.34,su=smoothstep(k0,k0+.03,gu)*step(.01,vC.z);alb=mix(alb,suc(.25+.55*smoothstep(k0,k0+.2,gu)),su*.94);rug=mix(rug,.12,su);NN=normalize(NN+Ng*su*.5);
      float s2=smoothstep(.75-.5*vC.w,1.,n)*vC.w;alb=mix(alb,vec3(.018),s2*.75);rug=mix(rug,.9,s2*.6);
      lum+=vec3(.42,.66,.95)*pow(1.-max(0.,dot(NN,V)),2.6)*cerne*(.10+.16*(1.-nuit));
      `:genre==='arme'?`
      // vC.y : munitions 0..1, vC.z : chaleur, vC.w : lueur propre, vD.rgb : couleur de la lueur
      if(vK==1){float f=vC.y;lum=(f<.26?vec3(1.,.12,.05)*(.6+.4*sin(temps*12.)):vec3(.95,.62,.16))*lueur*2.2;}else if(vK==2){float h=vC.z;vec3 k=vec3(1.9,.32,.04)*h+vec3(1.6,1.0,.35)*max(0.,h-.6)*2.;lum=k*k*(.7+.3*n)*2.;alb=mix(alb,alb*.5,h);}else if(vK==3)lum=vD.rgb*vC.w*lueur*3.;else lum=alb*lueur;
      `:genre==='baudet'?`
      // Le Baudet : vC.y etat, vC.z peur, vC.w ouverture de l'iris, vD.x chalumeau
      if(vK==1)lum=mix(vec3(2.3,1.25,.38),vec3(2.6,.62,.16),vC.z)*vC.w*lueur*1.7*step(.01,vC.y);else if(vK==2)lum=vec3(1.4,2.4,4.2)*vD.x*lueur*4.;else if(vK==3)lum=mix(vec3(1.6,.14,.05)*(.5+.5*sin(temps*9.)),vec3(.35,1.3,.5),step(.4,vC.y))*lueur*1.2;else lum=alb*lueur*1.4;
      float s2=smoothstep(.35+.5*vC.y,1.,n)*(1.-vC.y);alb=mix(alb,vec3(.018),s2*.7);rug=mix(rug,.92,s2);
      `:genre==='bete'?`
      // Grande bete : vC.y blessure, vC.z brulure
      float bl=vC.y,s1=smoothstep(.72-.34*bl,.84-.30*bl,n)*smoothstep(.50,.86,pow(1.-abs(n2*2.-1.),3.)+.25*bl*n)*step(.01,bl);alb=mix(alb,suc(.45+.55*n2),s1*.95);rug=mix(rug,.13,s1);alb=mix(alb,vec3(.01),vC.z);lum=alb*lueur*2.+suc(1.)*s1*.04;F0=.045;
      `:`
      // Tourelles : vC.y etat (1 bien, 0 detruite), vC.z chaleur, vC.w eclat
      if(vK==1)lum=mix(vec3(1.,.10,.04),vec3(.12,.9,1.),step(.35,vC.y))*lueur*2.4*step(.01,vC.y);else if(vK==2){float h=vC.z;lum=vec3(1.9,.32,.04)*h*h*2.;}else lum=alb*lueur*1.4*step(.01,vC.y);
#ifdef AILE
      // La membrane laisse passer le soleil
      trans=1.5*smoothstep(.03,.13,alb.r);
#endif

      float s2=smoothstep(.35+.5*vC.y,1.,n)*(1.-vC.y);alb=mix(alb,vec3(.018),s2*.8);rug=mix(rug,.92,s2);lum+=vec3(1.,.6,.3)*vC.w*.25;
      `)+`rug*=1.-.45*pluie*(.35+.65*max(NN.y,0.));`});
  MATA.set(c,r);return r;
}
class LotActeur extends LotBase{
  constructor(scene,ombres,nom,l,places,genre='tour',o={}){const m=M[nom],L=m.lods[min(l,m.lods.length-1)];super(L,places,16,['iA','iB','iC','iD']);const r=matActeur(m,L,genre);this.monter(scene,r.m,ombres,o.ombre===false?null:r.pro,o.casc??3)}
  ajoute(x,y,z,e,q,ligne,a=1,b=0,c=0,d=0,f=0,g=0,h=0){if(this.k>=this.places&&!this.agrandir())return;const t=this.t,o=this.k++*16;t[o]=x;t[o+1]=y;t[o+2]=z;t[o+3]=e;t[o+4]=q.x;t[o+5]=q.y;t[o+6]=q.z;t[o+7]=q.w;t[o+8]=ligne;t[o+9]=a;t[o+10]=b;t[o+11]=c;t[o+12]=d;t[o+13]=f;t[o+14]=g;t[o+15]=h}
}
class Pose{
  constructor(nom){const o=this.o=M[nom].os,n=o.noms.length;this.q=Array.from({length:n},()=>new T.Quaternion());this.p=Array.from({length:n},()=>new V3());this.l=Array.from({length:n},()=>new T.Quaternion());this.d=Array.from({length:n},()=>new V3());this.e=new Float32Array(n).fill(1);this.ligne=ligneLibre++%ACT_N}
  i(n){return this.o.i[n]}
  repos(){for(const q of this.l)q.identity();for(const d of this.d)d.set(0,0,0);return this}
  tourne(n,x,y=0,z=0){this.l[this.o.i[n]].setFromEuler(EUL.set(x,y,z,'YXZ'));return this}
  calcul(de=0){const {parent,p:T0}=this.o;for(let i=de;i<this.q.length;i++){const k=parent[i];if(k<0){this.q[i].copy(this.l[i]);this.p[i].copy(T0[i]).add(this.d[i])}else{this.q[i].multiplyQuaternions(this.q[k],this.l[i]);this.p[i].copy(T0[i]).sub(T0[k]).add(this.d[i]).applyQuaternion(this.q[k]).add(this.p[k])}}return this}
  // Deux segments vers une cible, dans le repere du modele
  ik(a,b,bout,cible,pole){
    const o=this.o,ia=o.i[a],ib=o.i[b],A=this.p[ia],l1=K1.copy(o.p[ib]).sub(o.p[ia]).length(),l2=K2.copy(bout).sub(o.p[ib]).length(),d=K3.copy(cible).sub(A);let L=d.length();const mx=(l1+l2)*.999;if(L>mx){d.multiplyScalar(mx/L);L=mx}L=max(L,abs(l1-l2)*1.02+1e-4);
    const u=d.normalize(),x=(l1*l1-l2*l2+L*L)/(2*L),y=sqrt(max(0,l1*l1-x*x)),p=K4.copy(pole);p.addScaledVector(u,-p.dot(u)).normalize();const K=K5.copy(A).addScaledVector(u,x).addScaledVector(p,y),E=K6.copy(A).addScaledVector(u,L);
    this.q[ia].setFromUnitVectors(K1.normalize(),K7.copy(K).sub(A).normalize());this.p[ib].copy(K);this.q[ib].setFromUnitVectors(K2.normalize(),K7.copy(E).sub(K).normalize());return E;
  }
  // Comme ik, pour une vraie charniere : les deux segments tournent autour du meme axe, le coude ne se vrille pas
  charniere(a,b,bout,cible,pole){const E=this.ik(a,b,bout,cible,pole),o=this.o,ia=o.i[a],ib=o.i[b],A=this.p[ia],K=this.p[ib],r1=KC[0].subVectors(o.p[ib],o.p[ia]).normalize(),r2=KC[1].subVectors(bout,o.p[ib]).normalize(),X=KC[2].subVectors(E,A).normalize().cross(pole).normalize();if(r1.y*r2.z>r1.z*r2.y)X.negate();this.cadre(ia,r1,KC[3].subVectors(K,A).normalize(),X);this.cadre(ib,r2,KC[3].subVectors(E,K).normalize(),X);return E}
  cadre(i,r,d,X){KM[0].makeBasis(KC[6],r,KC[4].crossVectors(KC[6],r)).transpose();this.q[i].setFromRotationMatrix(KM[1].makeBasis(X,d,KC[5].crossVectors(X,d)).multiply(KM[0]))}
  suit(n,q){const o=this.o,i=o.i[n],k=o.parent[i];if(q)this.q[i].copy(q);else this.q[i].copy(this.q[k]).multiply(this.l[i]);this.p[i].copy(o.p[i]).sub(o.p[k]).applyQuaternion(this.q[k]).add(this.p[k]);return this}
  point(n,v,o=new V3()){const i=this.o.i[n];return o.copy(v).sub(this.o.p[i]).applyQuaternion(this.q[i]).add(this.p[i])}
  ecrire(){
    const T0=this.o.p,t=osActeurs;let o=this.ligne*ACT_L*12;
    for(let i=0;i<this.q.length;i++,o+=12){const {x,y,z,w}=this.q[i],e=this.e[i],p=this.p[i],r=T0[i],a=(1-2*(y*y+z*z))*e,b=2*(x*y-z*w)*e,c=2*(x*z+y*w)*e,d=2*(x*y+z*w)*e,f=(1-2*(x*x+z*z))*e,g=2*(y*z-x*w)*e,h=2*(x*z-y*w)*e,j=2*(y*z+x*w)*e,k=(1-2*(x*x+y*y))*e;
      t[o]=a;t[o+1]=b;t[o+2]=c;t[o+3]=p.x-a*r.x-b*r.y-c*r.z;t[o+4]=d;t[o+5]=f;t[o+6]=g;t[o+7]=p.y-d*r.x-f*r.y-g*r.z;t[o+8]=h;t[o+9]=j;t[o+10]=k;t[o+11]=p.z-h*r.x-j*r.y-k*r.z}
    tActeurs.needsUpdate=true;return this;
  }
}
const KC=Array.from({length:6},()=>new V3()).concat(new V3(1,0,0)),KM=[new T.Matrix4(),new T.Matrix4()],K1=new V3(),K2=new V3(),K3=new V3(),K4=new V3(),K5=new V3(),K6=new V3(),K7=new V3();

// ===== 45-fourmis-rendu.js
// La fourmi vue par la carte graphique. Aucune animation enregistree : pour chaque sommet, le shader sait a quelle patte et a quel
// segment il appartient, calcule ou le pied est pose (au sol reel, sur un mur ou sur un dos), puis plie hanche, femur et tibia.
// iPos position, echelle | iRot rotation | iMar phase, foulee, appui (0 sol, 1 plan du corps), fremissement
// iPose mandibules, abdomen replie, recroquevillement, tangage de la tete | iEtat pieces perdues, blessure*15 + graine, brulure, lueur
const VS_FOURMI=GLSL_Q+`
in vec4 iPos,iRot,iMar,iPose,iEtat;in vec4 aX;uniform vec3 J[34];uniform vec3 Fo[6];uniform vec4 al;out vec4 vE;out vec3 vL;out float vF,vS;
#ifdef LOIN
in vec4 couleur,lueurS;out vec4 vCol;out float vLu;
#else
in vec2 uvT;out vec2 vUvT;
#endif
mat3 rX(float a){float c=cos(a),s=sin(a);return mat3(1.,0.,0.,0.,c,s,0.,-s,c);}
mat3 rY(float a){float c=cos(a),s=sin(a);return mat3(c,0.,-s,0.,1.,0.,s,0.,c);}
mat3 rZ(float a){float c=cos(a),s=sin(a);return mat3(c,s,0.,-s,c,0.,0.,0.,1.);}
mat3 base(vec3 d,vec3 m){return mat3(d,m,cross(d,m));}
const float DP[6]=float[6](0.,.5,.54,.04,.08,.58);
void fourmi(vec3 p,vec3 n){
  int o=int(aX.z+.5);float gr=fract(iEtat.y),t=temps*(1.+.25*gr)+gr*61.,e=iPos.w,A=iMar.y,am=clamp(A/al.x,0.,1.2),fr=iMar.w;int perdu=int(iEtat.x+.5);
  vL=p;vF=aX.y/255.;vS=p.y;bool cache=false;
  // Le corps respire, roule sur ses appuis et plonge a chaque pas
  float ph=iMar.x*6.28318,ble=floor(iEtat.y)/15.;
  // Chaque coup laisse un enfoncement : thorax, puis abdomen, puis tete. La carapace rentre, et le corps se tord autour
  #ifndef TRES_LOIN
  if(ble>.05&&o<10){for(int k=0;k<4;k++){float s=smoothstep(.04+.20*float(k),.20+.20*float(k),ble);if(s<=0.)break;vec3 r=fract(sin(vec3(gr*91.7+float(k)*7.3,gr*47.3+float(k)*3.1,gr*73.1+float(k)*5.7))*4375.85)-.5;vec3 a=k==1||k==3?J[9]+vec3(0.,.05,-.50)*al.z:k==2?J[1]+vec3(0.,.05,.28)*al.z:J[0],b=vec3(sign(r.x)*.36+r.x*.3,.20+r.y*.4,0.)*al.z,c=a+b+vec3(0.,0.,r.z*.7)*al.z,di=-normalize(b);float R=(.52+.2*r.z)*al.z,d=distance(p,c)/R,f=exp(-d*d*3.2)*s;p+=di*f*.54*al.z;n=normalize(n-(p-c)*f*(1.-f)*4.5/al.z);}}
  #endif
  vec3 bal=vec3(sin(ph)*.030,abs(sin(ph))*.045-.02,0.)*am*al.z;bal.y-=ble*.20*al.z;mat3 Rc=rZ(sin(ph)*.045*am+(gr-.5)*.75*ble)*rX(sin(ph*2.+.6)*.022*am);
  if(o<10){mat3 R=mat3(1.);vec3 q=p;
    if(o>=1&&o<=7){float ex=(1.-am)*.5+.25;mat3 Rt=rY((sin(t*1.1)*.16+sin(t*2.7+1.)*.07)*ex+sin(ph)*.05*am)*rX(iPose.w+sin(t*1.7)*.05*ex);
      if(o==2||o==3){float s=o==2?1.:-1.,ou=iPose.x*.62+max(0.,sin(t*13.))*.10*fr;mat3 K=rY(s*ou);q=J[o]+K*(q-J[o]);R=K;if((perdu>>(o+8)&1)==1)cache=true;}
      else if(o>=4){float s=(o&1)==0?1.:-1.;int b=(o&1)==0?4:5;float a1=sin(t*4.3+s*1.3)*.22+sin(t*7.1+s*2.)*.10,a2=sin(t*3.1+s*.7)*.20;mat3 K=rY(s*(.10+a2))*rX(a1-.15*am);if(o>=6){mat3 K2=rX(sin(t*6.7+s*2.4)*.30+a1*.5)*rY(s*sin(t*5.3)*.18);q=J[o]+K2*(q-J[o]);R=K2;}q=J[b]+K*(q-J[b]);R=K*R;int bi=(o&1)==0?8:9;if((perdu>>bi&1)==1)cache=true;}
      q=J[1]+Rt*(q-J[1]);R=Rt*R;if((perdu>>6&1)==1)cache=true;}
    else if(o>=8){float c=-iPose.y,on=sin(t*1.3)*.025+sin(ph*2.+1.2)*.05*am;c+=ble*(gr-.35)*.9;mat3 Kp=rX(c*.85+on)*rY((gr-.5)*1.1*ble),Kg=rX(c*1.35+on*1.4)*rY(sin(ph+.5)*.07*am+sin(t*.9)*.03);if(o==9){q=J[9]+Kg*(q-J[9]);R=Kg;if((perdu>>7&1)==1)cache=true;}q=J[8]+Kp*(q-J[8]);R=Kp*R;}
    if((o==0||o==8)&&(perdu>>12&1)==1)cache=true;p=J[0]+Rc*(q-J[0])+bal;n=Rc*R*n;
  }else{
    int k=o-10,L=k/4,s=k%4,h=10+L*4;float cote=(L&1)==0?1.:-1.;vec3 C=J[0]+Rc*(J[h]-J[0])+bal,Te=J[h+1],Ge=J[h+2],Ch=J[h+3],F=Fo[L];
    if((perdu>>L&1)==1&&(s>0||(perdu>>12&1)==1))cache=true;
    // Le pas : appui long, vol bref, pieds en deux tripodes
    float f=fract(iMar.x+DP[L]+(gr-.5)*.03),be=.60,av,lv=0.;if(f<be)av=.5-f/be;else{float u=(f-be)/(1.-be);av=-.5+u*u*(3.-2.*u);lv=sin(3.14159*u);}
    vec3 v=vec3(sin(t*9.+float(L)*2.1),sin(t*11.+float(L)*1.7),sin(t*8.+float(L)*2.9))*fr;
    vec3 fo=F+vec3(0.,0.,av*A)+v*vec3(.10,.0,.12)*al.z;
    // Ou est le sol sous ce pied ?
    float dy=0.;
    #ifndef TRES_LOIN
    if(iMar.z<.5){vec3 W=iPos.xyz+tq(iRot,fo*e);float g=haut(W.xz);vec3 nb=tq(iRot,vec3(0.,1.,0.));dy=clamp((g-W.y)*max(nb.y,.35)/e,-.95*al.z,.95*al.z);}
    #endif
    fo.y+=dy+lv*(al.y*(.35+.65*am)+.18*al.z*fr)+max(0.,v.y)*.16*al.z;
    // Morte ou renversee : les pattes se referment sous le ventre
    fo=mix(fo,vec3(cote*al.w*.14,al.z*(.42+.10*sin(gr*40.+float(L))),C.z*.55+(gr-.5)*.4*al.z),iPose.z);
    float ta=atan(fo.x-C.x,fo.z-C.z)-atan(F.x-J[h].x,F.z-J[h].z);ta=clamp(atan(sin(ta),cos(ta)),-.9,.9);
    mat3 Kh=Rc*rY(ta*.55);vec3 Tt=C+Kh*(Te-J[h]);
    vec3 tr=F-Ch;mat3 Kt=rY(ta*.9);vec3 ty=Kt*tr;ty.y-=lv*.35*length(tr);ty*=length(tr)/max(length(ty),1e-3);vec3 Cc=fo-ty;
    float a=distance(Te,Ge),b=distance(Ge,Ch);vec3 D=Cc-Tt;float Ld=length(D),l2=clamp(Ld,abs(a-b)+.03,(a+b)*.996);vec3 u=D/max(Ld,1e-3);Cc=Tt+u*l2;
    float x=(a*a-b*b+l2*l2)/(2.*l2),y=sqrt(max(0.,a*a-x*x));vec3 po=normalize(vec3(cote*.30,1.,0.)),pp=normalize(po-u*dot(po,u));vec3 Gg=Tt+u*x+pp*y;
    vec3 m0=normalize(cross(Ch-Te,Ge-Te)),m1=normalize(cross(Cc-Tt,Gg-Tt));mat3 R;
    if(s==0){R=Kh;p=C+R*(p-J[h]);}
    else if(s==1){R=base((Gg-Tt)/a,m1)*transpose(base((Ge-Te)/a,m0));p=Tt+R*(p-Te);}
    else if(s==2){R=base((Cc-Gg)/b,m1)*transpose(base((Ch-Ge)/b,m0));p=Gg+R*(p-Ge);}
    else{vec3 d0=normalize(tr),d1=normalize(ty);vec3 e0=normalize(cross(vec3(0.,1.,0.),d0)),e1=normalize(cross(vec3(0.,1.,0.),d1));R=base(d1,e1)*transpose(base(d0,e0));p=Cc+R*(p-Ch);}
    n=R*n;
  }
  if(cache)p=J[0];
  gP=tq(iRot,p*e)+iPos.xyz;gN=normalize(tq(iRot,n));vE=vec4(floor(iEtat.y)/15.,gr,iEtat.z,iEtat.w);
  #ifdef LOIN
  vCol=couleur;vLu=lueurS.x;
  #else
  vUvT=uvT;
  #endif
}`;
const MATF=new Map();
function matFourmi(m,loin,tres){
  const c=m.nom+loin+tres;if(MATF.has(c))return MATF.get(c);const P=m.os.p,B=[];for(const k of [1,2,3])for(const s of 'gd')B.push(m.points[`bout${k}_${s}`]);
  const larg=max(...B.map(b=>abs(b.x))),u={J:{value:P},Fo:{value:B},al:{value:new T.Vector4(m.foulee??1.7,.34*P[0].y,P[0].y,larg)}};if(!loin){u.tA={value:m.tA};u.tB={value:m.tB}}
  const r=matiere({nom:'fourmi'+loin+tres,fin:'if(fondu<.06)discard;gl_FragColor.a=fondu<1.?clamp(fondu+(grain(gl_FragCoord.xy)-.5)*.2,0.,1.):1.;',double:false,def:{...(loin?{LOIN:1}:{}),...(tres?{TRES_LOIN:1}:{})},u,vs:VS_FOURMI,vp:'fourmi(position,normal)',fs:GLSL_REL+GLSL_TEX+GLSL_SUC+'in vec4 vE;in vec3 vL;in float vF,vS;',
    fm:`float di=distance(vMonde,cameraPosition);{vec3 ax=heros-cameraPosition;float al=length(ax),tt=clamp(dot(vMonde-cameraPosition,ax)/(al*al),-.2,1.05),dc=min(di/1.9,distance(vMonde,cameraPosition+ax*tt)/1.45);fondu=smoothstep(.22,1.,dc);}`+GLSL_LIRE+`
      float gr=vE.y;vec3 q=vL*.9+gr*23.;float n=texture(tBruit,q.zy*.23+q.x*.19).r,n2=texture(tBruit,q.xz*.71+q.y*.53).g;
      alb*=.72+.62*fract(gr*7.31);alb*=mix(vec3(1.),vec3(1.22,.94,.74),fract(gr*3.17)*.6);
      #ifndef LOIN
      if(di<9.){vec2 m2=texture(tBruit,vUvT*21.).rg-.5;NN=normalize(NN+(dFdx(vMonde)*0.+cross(NN,vec3(m2,.0)))*.22*smoothstep(9.,3.,di));}
      #endif
      // Reflets irises de la chitine, plus forts aux angles rasants
      float nv=max(dot(NN,V),0.),fz=1.-nv;vec3 ir=.5+.5*cos(6.2832*(nv*1.35+n*.5+vec3(.0,.33,.67)+gr));F0=.045;alb+=ir*vec3(.012,.020,.030)*fz*fz*(1.-vE.z);
      trans=vF*.85*(1.-vE.z);
      // Poussiere du sol sur le bas des pattes
      float po=smoothstep(.55,.05,vS)*.55;alb=mix(alb,vec3(.16,.125,.085),po*(.4+.6*n));rug=mix(rug,.9,po*.8);
      // Blessures : la carapace cede par plaques, les sucs coulent et brillent
      float bl=vE.x;if(bl>.02){float kk=texture(tBruit,q.zy*.50+q.x*.37).a*.70+texture(tBruit,q.xz*1.15+q.y*.8).a*.30,k0=.77-.33*bl,s=smoothstep(k0,k0+.028,kk),bo=smoothstep(k0-.07,k0-.01,kk);alb=mix(alb,vec3(.020,.017,.012),bo*.75);rug=mix(rug,.75,bo);alb=mix(alb,suc(.04+.56*smoothstep(k0,k0+.20,kk)),s*.95);rug=mix(rug,.09,s);NN=normalize(NN+(n2-.5)*s*.6);lum+=suc(1.)*s*(.012+.028*nuit);}
      // Brulure
      alb=mix(alb,vec3(.010,.009,.008),vE.z*.96);rug=mix(rug,.94,vE.z);met*=1.-vE.z;{float fi=smoothstep(.63,.78,texture(tBruit,q.zx*1.9+q.y*.7).g)*smoothstep(.44,.62,n);lum+=vec3(2.6,.40,.045)*vE.z*fi*max(0.,vE.w)*(.7+.3*sin(temps*3.+gr*30.));}
      lum+=alb*lueur*(2.2*vE.w+.2);rug*=1.-.42*pluie*(.3+.7*max(NN.y,0.));ao*=smoothstep(-.2,.9,vS)*.35+.65;`});
  r.m.alphaToCoverage=true;MATF.set(c,r);return r;
}
class LotFourmi extends LotBase{
  constructor(scene,ombres,nom,l,places,ombreSeule=false){const m=M[nom],L=m.lods[min(l,m.lods.length-1)];super(L,places,20,['iPos','iRot','iMar','iPose','iEtat']);const r=matFourmi(m,!!L.a.couleur,l>=4);this.monter(scene,ombreSeule?null:r.m,ombres,ombreSeule?r.pro:null,3)}
}

// ===== 50-effets.js
// Particules, traits et lumieres. Tout est dessine apres le decor, avec sa profondeur : les fumees se fondent dans les surfaces.
const FEU=0,FUMEE=1,ETINCELLE=2,ECLAT=3,ONDE=4,DEBRIS=5,HALO=6,GOUTTE=7,NPART=24000,NTRAIT=2048;
class Effets{
  constructor(rendu){
    this.r=rendu;const scene=rendu.fx,g=new T.InstancedBufferGeometry(),pl=new T.PlaneGeometry(2,2);g.setAttribute('position',pl.attributes.position);g.setIndex(pl.index);this.t=new Float32Array(NPART*20).fill(-99);this.b=new T.InstancedInterleavedBuffer(this.t,20,1);this.b.setUsage(T.DynamicDrawUsage);for(let i=0;i<5;i++)g.setAttribute('a'+i,new T.InterleavedBufferAttribute(this.b,4,i*4));g.instanceCount=NPART;this.k=0;this.f=0;
    const mix1={transparent:true,depthWrite:false,depthTest:false,blending:T.CustomBlending,blendEquation:T.AddEquation,blendSrc:T.OneFactor,blendDst:T.OneMinusSrcAlphaFactor,glslVersion:T.GLSL3};
    const PR='uniform sampler2D tP;uniform vec4 pj;uniform vec2 rs;float zScene(){float d=texelFetch(tP,ivec2(gl_FragCoord.xy),0).r*2.-1.;return pj.w/(d+pj.z);}\n';
    // a0 position, naissance | a1 vitesse, vie | a2 tailles, type, hasard | a3 couleur, alpha | a4 frein, chute, etirement, rampe au sol
    const m=new T.Mesh(g,new T.ShaderMaterial({...mix1,uniforms:{...U,...rendu.zu,ambC:{value:new T.Color(1,1,1)},solC:{value:new T.Color(1,1,1)}},vertexShader:GLSL_BASE+`
      in vec4 a0,a1,a2,a3,a4;out vec2 q;out vec4 c,d;out vec3 w;out float so,vz;
      void main(){float t=temps-a0.w,u=t/a1.w;if(u<0.||u>=1.){gl_Position=vec4(2.,2.,2.,1.);return;}
        float k=a4.x,e=k>.001?(1.-exp(-k*t))/k:t;vec3 p=a0.xyz+a1.xyz*e;p.y-=a4.y*(k>.001?(t-e)/k:t*t*.5);if(a2.z<1.5&&a2.z>.5)p.xz+=vent*vec2(.55)*t*t*.35;
        float s=mix(a2.x,a2.y,a2.z<.5?1.-pow(1.-u,3.):sqrt(u));q=position.xy;c=a3;d=vec4(u,a2.z,a2.w,s);if(a4.w>.5){float h=haut(p.xz)+s*.35;p.y=max(p.y,h);}
        if(a2.z>3.5&&a2.z<4.5){p.xz+=position.xy*s;p.y=max(haut(p.xz)+.30,p.y-1e3);so=1.;w=p;vec4 m=viewMatrix*vec4(p,1.);vz=-m.z;gl_Position=projectionMatrix*m;return;}
        vec4 m=viewMatrix*vec4(p,1.);c.a*=smoothstep(s*.2+.25,s*.8+2.2,-m.z);if(a2.z>1.5)c.rgb*=smoothstep(.2,1.4,-m.z);if(a2.z>.5&&a2.z<1.5)c.a*=.45+.55*smoothstep(4.,24.,-m.z);float r=a2.w*6.283+(a2.z<1.5?(a2.w-.5)*u*1.7:0.);
        if(a4.z>.0){vec3 v=a1.xyz*exp(-k*t);v.y-=a4.y*(k>.001?e:t);vec3 g=(viewMatrix*vec4(v,0.)).xyz;float l=length(g.xy);vec2 a=l>.01?g.xy/l:vec2(0.,1.);m.xy+=a*position.y*(s+a4.z*length(v))+vec2(-a.y,a.x)*position.x*s;}
        else{float z=sin(r),y=cos(r);m.xy+=mat2(y,z,-z,y)*position.xy*s;}
        vz=-m.z;w=p+(inverse(viewMatrix)*vec4(m.xyz-(viewMatrix*vec4(p,1.)).xyz,0.)).xyz;so=smoothstep(-.05,.5,(w.y-haut(w.xz))/max(s,.25));gl_Position=projectionMatrix*m;}`,
      fragmentShader:GLSL_BASE+PR+`in vec2 q;in vec4 c,d;in vec3 w;in float so,vz;uniform vec3 ambC,solC;layout(location=0) out vec4 S;
      void main(){float zs=zScene();if(zs<vz-.02)discard;float dou=clamp((zs-vz)/max(d.w*.55,.06),0.,1.),r=length(q),u=d.x;vec4 o;
        if(d.y<.5){vec2 p=q*.36+d.z*7.;float n=texture(tBruit,p+vec2(0.,-u*.22)).r*.60+texture(tBruit,p*2.3-u*.1).g*.27+texture(tBruit,p*4.7-u*.3).g*.13;float f=smoothstep(1.,.28,r+(n-.5)*1.35);float v=smoothstep(u*1.15-.22,u*1.15+.22,n*.95+.16-r*.30);f*=v*dou;if(f<.01)discard;
          float ch=clamp((n*1.35+.22-r*.55)*(1.35-u*1.5),0.,1.);vec3 e=c.rgb*(pow(ch,1.6)*2.2+.05)*vec3(1.,.50+.60*ch,.30+.80*ch)+c.rgb*c.rgb*pow(ch,5.)*2.2;float fu=smoothstep(.25,.85,u);o=vec4(e*f*(1.-fu*.85)+vec3(.045,.038,.034)*(ambC+solC*.4)*f*fu,f*mix(.55,.86,fu))*c.a;}
        else if(d.y<1.5){vec2 p=q*.30+d.z*5.;float n=texture(tBruit,p+vec2(u*.05,-u*.09)).r*.60+texture(tBruit,p*2.6).g*.28+texture(tBruit,p*6.1).g*.12;float f=smoothstep(1.,.15,r+(n-.5)*1.15)*smoothstep(0.,.07,u)*pow(1.-u,1.25)*dou;f*=smoothstep(u*.55-.1,u*.55+.35,n+.12);if(f<.006)discard;
          vec2 k=vec2(texture(tBruit,p+vec2(.014,0.)).r-n*.6-.2,texture(tBruit,p+vec2(0.,.014)).r-n*.6-.2);vec3 N=normalize(vec3(q*.75-k*2.6,.75)),L=normalize((viewMatrix*vec4(soleilDir,0.)).xyz);float l=clamp(.40+dot(N,L)*.75,.06,1.3),tr=pow(max(dot(normalize(w-cameraPosition),soleilDir),0.),6.)*(1.-f)*1.4;o=vec4(c.rgb*(ambC*(.75+.35*N.y)+solC*(l+tr))*f*c.a,f*c.a);}
        else if(d.y<2.5){float f=(1.-abs(q.x))*smoothstep(1.,.0,abs(q.y));f*=f*(1.-u*u);o=vec4(c.rgb*f*c.a*2.,0.);}
        else if(d.y<3.5){float a=atan(q.y,q.x),ra=.55+.45*texture(tBruit,vec2(a*.4775*2.,d.z)).r*1.6;float f=pow(max(0.,1.-r/ra),2.)*2.4+pow(max(0.,1.-abs(q.x)*7.),2.)*max(0.,1.-abs(q.y))*.7+pow(max(0.,1.-abs(q.y)*7.),2.)*max(0.,1.-abs(q.x))*.7;o=vec4(c.rgb*f*(1.-u)*(1.-u)*c.a*2.4,0.);}
        else if(d.y<4.5){float n=texture(tBruit,vec2(atan(q.y,q.x)*.95493,d.z)).r;float f=smoothstep(1.,.90,r)*smoothstep(.55+.2*n,.93,r)*pow(1.-u,1.6);if(f<.004)discard;o=vec4(c.rgb*f*c.a*(.5+n),f*c.a*.35);}
        else if(d.y<5.5){float to=cos(u*(9.+d.z*14.)+d.z*40.);vec2 g=vec2(q.x/(.22+.78*abs(to)),q.y);float e=max(max(dot(g,vec2(.87,.5)),dot(g,vec2(-.96,.28+d.z*.4))),max(dot(g,vec2(.1,-1.)),dot(g,vec2(.35,.94))));if(e>.52)discard;o=vec4(c.rgb*(ambC*.8+solC*(.35+.9*max(to,0.)+.4*q.y))*(1.-u*.3),1.)*step(u,.96);}
        else if(d.y<6.5){float f=pow(max(0.,1.-r),2.4)*(1.-u)*smoothstep(0.,.12,u)*dou;o=vec4(c.rgb*f*c.a*2.,0.);}
        else{float n=texture(tBruit,q*.21+d.z*3.).r;float f=smoothstep(.80,.60,r+(n-.5)*.9);if(f<.02)discard;vec3 N=normalize(vec3(q*1.1,.5));vec3 L=normalize((viewMatrix*vec4(soleilDir,0.)).xyz);float sp=pow(max(0.,dot(reflect(-L,N),vec3(0.,0.,1.))),22.);o=vec4(c.rgb*(ambC+solC*(.35+.6*max(dot(N,L),0.)))+solC*sp*.9+ambC*.12*pow(1.-N.z,2.),1.)*f*c.a*(1.-u*u*u);}
        if(d.y<1.5)o*=so;vec3 h=brumer(vec3(0.),w);float z=1.-clamp((brumer(vec3(1.),w)-h).g,0.,1.);o.rgb=o.rgb*(1.-z)+h*o.a;S=o;}`}));
    m.frustumCulled=false;m.renderOrder=8;scene.add(m);this.m=m;
    // Traits : balles tracantes, rayons, arcs
    const h=new T.InstancedBufferGeometry(),pt=new T.PlaneGeometry(2,1,1,1),n=NTRAIT;h.setAttribute('position',pt.attributes.position);h.setIndex(pt.index);h.instanceCount=n;this.tt=new Float32Array(n*16).fill(-99);this.tb=new T.InstancedInterleavedBuffer(this.tt,16,1);this.tb.setUsage(T.DynamicDrawUsage);for(let i=0;i<4;i++)h.setAttribute('a'+i,new T.InterleavedBufferAttribute(this.tb,4,i*4));this.tk=0;this.tn=0;
    const q=new T.Mesh(h,new T.ShaderMaterial({...mix1,side:T.DoubleSide,uniforms:{...U,...rendu.zu},vertexShader:GLSL_BASE+`in vec4 a0,a1,a2,a3;out vec2 q;out vec4 c;out float u,ty,vz;
      void main(){float t=temps-a0.w;u=t/a1.w;if(u<0.||u>=1.){gl_Position=vec4(2.,2.,2.,1.);return;}vec3 A=a0.xyz,B=a1.xyz;ty=a3.x;float L=length(B-A);vec3 D=(B-A)/max(L,.001);float s=position.y+.5;
        if(ty<.5){float v=a3.y,f=t*v,l=a3.z;A+=D*clamp(f-l,0.,L);B=a0.xyz+D*clamp(f,0.,L);}vec3 p=mix(A,B,s),e=normalize(cross(D,normalize(cameraPosition-p)));float w=a2.w;if(ty>.5)w*=1.-u*.65;w=max(w,length(cameraPosition-p)*.0011);
        p+=e*position.x*w;q=vec2(position.x,s);c=vec4(a2.rgb,1.);vec4 m=viewMatrix*vec4(p,1.);vz=-m.z;gl_Position=projectionMatrix*m;}`,
      fragmentShader:GLSL_BASE+PR+'in vec2 q;in vec4 c;in float u,ty,vz;layout(location=0) out vec4 S;void main(){if(zScene()<vz-.03)discard;float x=abs(q.x),f=pow(1.-x,2.)+pow(max(0.,1.-x*3.2),2.)*2.2;if(ty<.5)f*=smoothstep(0.,.8,q.y);else f*=(1.-u)*(1.-u);S=vec4(c.rgb*f*1.7+vec3(1.)*pow(max(0.,1.-x*4.),3.)*(ty<.5?q.y:1.-u)*max(c.r,max(c.g,c.b))*.8,0.);}'}));
    q.frustumCulled=false;q.renderOrder=9;scene.add(q);
    this.lum=Array.from({length:6},()=>{const l=new T.PointLight(0xffffff,0,60,1.7);rendu.scene.add(l);return {l,f:0,v:1}});this.sec=0;this.qual=1;this.flash=0;
  }
  vider(){this.t.fill(-99);this.tt.fill(-99);for(const b of [this.b,this.tb]){b.clearUpdateRanges();b.needsUpdate=true}this.f=0;this.tn=0;for(const l of this.lum)l.f=0;this.sec=0}
  p(ty,x,y,z,vx,vy,vz,vie,s0,s1,r,g,b,a,fr=0,gr=0,et=0,so=0,ret=0){const t=this.t,o=this.k*20;t[o]=x;t[o+1]=y;t[o+2]=z;t[o+3]=U.temps.value+ret;t[o+4]=vx;t[o+5]=vy;t[o+6]=vz;t[o+7]=vie;t[o+8]=s0;t[o+9]=s1;t[o+10]=ty;t[o+11]=random();t[o+12]=r;t[o+13]=g;t[o+14]=b;t[o+15]=a;t[o+16]=fr;t[o+17]=gr;t[o+18]=et;t[o+19]=so;this.k=(this.k+1)%NPART;this.f++}
  trait(A,B,w,vie,r,g,b,ty=1,v=0,l=0){const t=this.tt,o=this.tk*16;t[o]=A.x;t[o+1]=A.y;t[o+2]=A.z;t[o+3]=U.temps.value;t[o+4]=B.x;t[o+5]=B.y;t[o+6]=B.z;t[o+7]=vie;t[o+8]=r;t[o+9]=g;t[o+10]=b;t[o+11]=w;t[o+12]=ty;t[o+13]=v;t[o+14]=l;this.tk=(this.tk+1)%NTRAIT;this.tn++}
  // Un rayon tire en plein vol part toujours de la bouche de l'arme : ses n derniers traits suivent le tireur tant qu'ils vivent
  lier(n=1){this.at??=[];for(let k=1;k<=n;k++){const i=(this.tk-k+NTRAIT)%NTRAIT;this.at.push([i,this.tt[i*16+3],this.tt[i*16+7]])}}
  balle(A,B,c,w=.05,v=460,l=9){const d=A.distanceTo(B);this.trait(A,B,w,d/v+l/v,c[0],c[1],c[2],0,v,l)}
  arc(A,B,c,w=.09,vie=.16){const D=A.distanceTo(B),n=lim(ceil(D/.55),4,30),e=min(1.1,D*.075+.06),g=random()*99;let a=A.clone();for(let i=1;i<=n;i++){const t=i/n,b=new V3().lerpVectors(A,B,t),k=sin(PI*t)*e;if(i<n){b.x+=gn(t*5+g,1)*k*2.2+autour0(.16*e);b.y+=gn(t*5+g,31)*k*2.2+autour0(.16*e)+k*.35;b.z+=gn(t*5+g,61)*k*2.2+autour0(.16*e)}this.trait(a,b,w*.55,vie,c[0]*1.3,c[1]*1.3,c[2]*1.3);if(i%3===0)this.trait(a,b,w*3.2,vie*.8,c[0]*.10,c[1]*.10,c[2]*.12);if(random()<.09&&D>3){const f=b.clone();f.x+=autour0(D*.16);f.y+=autour0(D*.12);f.z+=autour0(D*.16);this.trait(b,f,w*.3,vie*.7,c[0]*.8,c[1]*.8,c[2]*.8)}a=b}}
  lumiere(x,y,z,f,r,g,b,po=60,v=8){let m=this.lum[0];for(const l of this.lum)if(l.f<m.f)m=l;if(m.f>f)return null;m.l.position.set(x,y,z);m.l.color.setRGB(r,g,b);m.l.distance=po;m.f=f;m.v=v;return m}
  // ty : feu, plasma, trou, glace. dist : distance a l'oeil, pour alleger au loin
  explosion(x,y,z,R,ty='feu',dist=60){
    const q=this.qual*(dist>170?.45:dist>90?.7:1),n=k=>max(1,round(k*q)),s=R/8,C=ty==='plasma'?[.35,.9,2.2]:ty==='trou'?[1.1,.35,2.4]:[2.6,.95,.20],V=5+R*1.15,auSol=y-sol(x,z)<R*.5?1:0;
    this.p(ECLAT,x,y+R*.12,z,0,0,0,.10+R*.003,R*.9,R*1.9,C[0],C[1],C[2],1.2);
    for(let i=n(11+R*1.1);i--;){const a=random()*TAU,e=random()*1.35,r=random()*R*.34,c=cos(e);this.p(FEU,x+cos(a)*r,y+R*.10+random()*R*.22,z+sin(a)*r,cos(a)*c*V*hasard(.3,1),sin(e)*V*hasard(.4,1.15),sin(a)*c*V*hasard(.3,1),hasard(.45,.85)+R*.022,R*.20,R*hasard(.42,.74),C[0],C[1],C[2],1,2.6,-1.5)}
    for(let i=n(9+R*.95);i--;){const a=random()*TAU,r=random()*R*.5,k=hasard(.07,.15);this.p(FUMEE,x+cos(a)*r,y+R*.25,z+sin(a)*r,cos(a)*2.2,R*hasard(.12,.50),sin(a)*2.2,hasard(3,6.4)+R*.09,R*.30,R*hasard(.75,1.4),k,k*.92,k*.86,.86,.85,-.22,0,0,.10)}
    if(auSol){
      for(let i=n(22+R*1.6);i--;){const a=random()*TAU,v=R*hasard(1.9,3.2);this.p(FUMEE,x+cos(a)*R*.2,y+.5,z+sin(a)*R*.2,cos(a)*v,hasard(.3,2.4),sin(a)*v,hasard(1,2.2)+R*.03,R*.10,R*hasard(.28,.50),.34,.28,.215,.50,2.5,0,0,1)}
      // Gerbe de terre : colonnes sombres et mottes qui retombent
      for(let i=n(10+R*1.1);i--;){const a=random()*TAU,e=hasard(.75,1.45),v=hasard(.7,1.3)*(7+R*1.35);this.p(FUMEE,x,y+.3,z,cos(a)*cos(e)*v,sin(e)*v,sin(a)*cos(e)*v,hasard(.7,1.4),R*.07,R*hasard(.20,.36),.15,.12,.088,.92,1.1,11,0,0)}
      this.p(ONDE,x,y,z,0,0,0,.30+R*.012,R*.15,R*1.9,C[0]*.6+.3,C[1]*.6+.3,C[2]*.6+.3,.8);
      for(let i=n(14+R*2.2);i--;){const a=random()*TAU,v=hasard(3,7+R*1.05);this.p(DEBRIS,x,y+.6,z,cos(a)*v,hasard(8,15+R*1.05),sin(a)*v,hasard(1.2,2.8),hasard(.05,.22)+s*.05,.05,.13,.105,.08,1,.12,23,0,1)}
    }
    for(let i=n(16+R*2);i--;){const a=random()*TAU,e=random()*1.4,v=hasard(10,20+R*1.9);this.p(ETINCELLE,x,y+.7,z,cos(a)*cos(e)*v,sin(e)*v,sin(a)*cos(e)*v,hasard(.4,1.3),.045+s*.02,.015,C[0]*2.4,C[1]*2.1,C[2]*2,1.4,1.0,17,.035)}
    this.lumiere(x,y+R*.55,z,R*R*7+90,...(ty==='feu'?[1,.58,.25]:[min(1,C[0]),min(1,C[1]),min(1,C[2])]),R*5.5+18,6.5);this.sec=max(this.sec,min(1.5,R/(8+dist*.5)));if(dist<R*3.2)this.flash=max(this.flash,(1-dist/(R*3.2))*.55);
  }
  // Un corps creve : gerbe de sucs, brume, gouttes lourdes, eclats de carapace
  sucs(x,y,z,dx,dy,dz,f=1,s=1){
    const q=this.qual*f,n=k=>max(1,round(k*q));for(let i=n(4);i--;)this.p(FUMEE,x,y,z,dx*hasard(1,8)+autour0(2.4),dy*hasard(1,5)+hasard(0,3),dz*hasard(1,8)+autour0(2.4),hasard(.3,.75),.18*s,.95*s,.27,.30,.055,.62,2.4,6);
    for(let i=n(10);i--;){const v=hasard(2,13);this.p(GOUTTE,x,y,z,dx*v+autour0(3.6),hasard(1,8)+dy*v,dz*v+autour0(3.6),hasard(.6,1.5),hasard(.035,.13)*s,.03,.30,.33,.045,1,.35,22,.028)}
    for(let i=n(3);i--;)this.p(DEBRIS,x,y,z,dx*hasard(2,10)+autour0(4),hasard(3,10),dz*hasard(2,10)+autour0(4),hasard(.8,1.6),hasard(.08,.2)*s,.05,.045,.040,.036,1,.2,22,0,1);
  }
  acide(x,y,z,R,dist=30){const n=k=>max(1,round(k*this.qual));for(let i=n(14);i--;){const a=random()*TAU,v=hasard(2,9);this.p(GOUTTE,x,y,z,cos(a)*v,hasard(3,10),sin(a)*v,hasard(.6,1.2),hasard(.06,.2),.03,.42,.62,.05,1,.4,20,.03)}for(let i=n(10);i--;){const a=random()*TAU,r=random()*R*.5;this.p(FUMEE,x+cos(a)*r,y,z+sin(a)*r,cos(a)*3,hasard(1,3.4),sin(a)*3,hasard(.9,2.2),.4,R*.55,.26,.34,.05,.6,1.8,-.4)}this.lumiere(x,y+1,z,55,.5,.9,.1,14,6)}
  poussiere(x,y,z,R,n=8,k=1){for(let i=0;i<n*this.qual;i++){const a=random()*TAU,r=random()*R*.5;this.p(FUMEE,x+cos(a)*r,y+.2,z+sin(a)*r,cos(a)*R*hasard(.4,1.3),hasard(.3,1.6)*k,sin(a)*R*hasard(.4,1.3),hasard(.8,2),R*.12,R*hasard(.4,.8),.34,.285,.22,.42,2.2,0,0,1)}}
  vieillir(dt){for(const l of this.lum){l.f*=exp(-dt*l.v);if(l.f<.6)l.f=0}this.sec*=exp(-dt*4.2);this.flash*=exp(-dt*9)}
  maj(dt){
    const E=G_CIEL.E,a=this.m.material.uniforms,k=1-E.nuit*.25;a.ambC.value.copy(U.cielC.value).multiplyScalar(1.15*k);let li=0;a.solC.value.copy(U.soleilC.value).multiplyScalar(.85*soleilVu(G_R.cam.position));
    for(const l of this.lum){l.l.intensity=l.f;li+=l.f}a.ambC.value.r+=min(.5,li*.0011);a.ambC.value.g+=min(.35,li*.0007);a.ambC.value.b+=min(.2,li*.0004);;
    const env=(b,k,f,n,s)=>{if(!f)return;b.clearUpdateRanges();if(f>=n)b.addUpdateRange(0,n*s);else{const d=(k-f+n)%n;if(d+f<=n)b.addUpdateRange(d*s,f*s);else{b.addUpdateRange(d*s,(n-d)*s);b.addUpdateRange(0,(d+f-n)*s)}}b.needsUpdate=true};
    if(this.at?.length){const b=G_J.bouche;this.at=this.at.filter(([i,t0,vie])=>{const o=i*16,t=this.tt;if(t[o+3]!==t0||U.temps.value-t0>vie)return false;t[o]=b.x;t[o+1]=b.y;t[o+2]=b.z;this.tn=max(this.tn,(this.tk-i+NTRAIT)%NTRAIT);return true})}
    env(this.b,this.k,this.f,NPART,20);this.f=0;env(this.tb,this.tk,this.tn,NTRAIT,16);this.tn=0;
  }
}
// Part de soleil recue par la camera, relief compris : sert a eclairer les fumees
let solVu=1,solT=0;function soleilVu(p){if((solT-=1)<0){solT=12;const d=U.soleilDir.value;let v=1;for(let t=4;t<420;t*=1.3){if(sol(p.x+d.x*t,p.z+d.z*t)>p.y+3+d.y*t){v=.15;break}}solVu+=(v-solVu)*.5}return solVu}

// ===== 55-debris.js
// Debris : chaque morceau de mur qui casse devient un objet qui vole, rebondit, roule, puis reste la ou il s'arrete.
const NDE=1100;
class Debris{
  constructor(){const f=()=>new Float32Array(NDE);for(const k of ['x','y','z','vx','vy','vz','wx','wy','wz','r','t','g','d','cx','cy','cz','m'])this[k]=f();this.q=new Float32Array(NDE*4);this.qf=new Float32Array(NDE*4);this.nom=new Array(NDE).fill('');this.c=new Int8Array(NDE);this.a=new Uint8Array(NDE);this.k=0;this.n=0}
  vider(){this.a.fill(0);this.k=0;this.n=0}
  // nom du modele, morceau (-1 : modele entier), centre dans le modele, demi-tailles, position, rotation, vitesse
  ajoute(nom,c,ce,b,x,y,z,q,vx,vy,vz,dg=.3){const i=this.k;this.k=(this.k+1)%NDE;this.n=max(this.n,i+1);this.nom[i]=nom;this.c[i]=c;this.cx[i]=ce[0];this.cy[i]=ce[1];this.cz[i]=ce[2];this.x[i]=x;this.y[i]=y;this.z[i]=z;this.q[i*4]=q.x;this.q[i*4+1]=q.y;this.q[i*4+2]=q.z;this.q[i*4+3]=q.w;this.vx[i]=vx;this.vy[i]=vy;this.vz[i]=vz;const s=[...b].sort((u,v)=>u-v);this.r[i]=max(.06,s[0]*.75+s[1]*.15);this.m[i]=8*b[0]*b[1]*b[2];const w=7/(1+this.m[i]*3);this.wx[i]=autour0(w);this.wy[i]=autour0(w);this.wz[i]=autour0(w);this.a[i]=2;this.t[i]=0;this.g[i]=random();this.d[i]=dg;this.ax=b.indexOf(s[0]);this.qf[i*4]=b.indexOf(s[0]);return i}
  maj(dt){
    for(let i=0;i<this.n;i++){const a=this.a[i];if(a<2)continue;this.t[i]+=dt;const o=i*4;
      if(a===3){const k=vers(9,dt);QA.set(this.q[o],this.q[o+1],this.q[o+2],this.q[o+3]).slerp(QB.set(this.qf[o],this.qf[o+1],this.qf[o+2],this.qf[o+3]),k);this.q[o]=QA.x;this.q[o+1]=QA.y;this.q[o+2]=QA.z;this.q[o+3]=QA.w;if(this.t[i]>.8)this.a[i]=1;continue}
      this.vy[i]-=21*dt;const x=this.x[i]+=this.vx[i]*dt,z=this.z[i]+=this.vz[i]*dt;this.y[i]+=this.vy[i]*dt;QA.set(this.q[o],this.q[o+1],this.q[o+2],this.q[o+3]);QB.set(this.wx[i]*dt*.5,this.wy[i]*dt*.5,this.wz[i]*dt*.5,1).normalize();QA.premultiply(QB);this.q[o]=QA.x;this.q[o+1]=QA.y;this.q[o+2]=QA.z;this.q[o+3]=QA.w;
      if(this.m[i]>.05&&random()<dt*10&&this.t[i]<1.2)G_FX.p(FUMEE,x,this.y[i],z,this.vx[i]*.2,this.vy[i]*.2,this.vz[i]*.2,hasard(.6,1.4),.15,.9,.42,.40,.36,.35,1.5);
      const g=praticable(x,z)+this.r[i];if(this.y[i]<g&&this.y[i]>g-1.6){this.y[i]=g;const v=-this.vy[i];if(v>2.2){if(v>6&&this.m[i]>.12){G_ESSAIM.zone(x,g,z,1+this.r[i],this.m[i]*v*55,{pousse:7,haut:3,brule:false,sansSouffle:1,genre:'chute'});G_FX.poussiere(x,g-this.r[i],z,1.4,4);G_SON?.a('gravats',x,g,z,.5)}this.vy[i]=v*.24;this.vx[i]*=.62;this.vz[i]*=.62;const w=1/this.r[i]*.35;this.wx[i]=this.vz[i]*w+autour0(1);this.wz[i]=-this.vx[i]*w+autour0(1);this.wy[i]*=.5}
        else if(hypot(this.vx[i],this.vz[i])<1.3||this.t[i]>7){ // arret : la plus petite dimension se met a la verticale
          this.a[i]=3;this.t[i]=0;const ax=this.qf[o]|0,n=normaleDe(HS,x,z,T1,.8);T2.set(ax===0?1:0,ax===1?1:0,ax===2?1:0).applyQuaternion(QA);if(T2.dot(n)<0)T2.negate();QB.setFromUnitVectors(T2,n).multiply(QA);this.qf[o]=QB.x;this.qf[o+1]=QB.y;this.qf[o+2]=QB.z;this.qf[o+3]=QB.w}
        else{const f=exp(-dt*3.2);this.vx[i]*=f;this.vz[i]*=f;this.vy[i]=0;normaleDe(H,x,z,T1,.5);this.vx[i]+=T1.x*9*dt;this.vz[i]+=T1.z*9*dt}}
      else if(this.y[i]<g-1.6&&this.t[i]>.4){this.vx[i]*=-.3;this.vz[i]*=-.3;this.y[i]+=.4}}
  }
  souffler(x,y,z,R,f){for(let i=0;i<this.n;i++){if(!this.a[i])continue;const dx=this.x[i]-x,dy=this.y[i]-y,dz=this.z[i]-z,d=hypot(dx,dy,dz);if(d>R)continue;const w=(1-d/R)*f/(1+this.m[i]*2.2),l=d||1;if(this.a[i]!==2){this.qf[i*4]=1;this.a[i]=2;this.t[i]=0}this.vx[i]+=dx/l*w;this.vz[i]+=dz/l*w;this.vy[i]+=abs(dy/l)*w*.6+w*.7;this.wx[i]=autour0(8);this.wz[i]=autour0(8)}}
  dessiner(cam,fr,lots){const c=cam.position,b=G_ESSAIM.bo;for(let i=0;i<this.n;i++){if(!this.a[i])continue;const x=this.x[i],y=this.y[i],z=this.z[i],d=hypot(x-c.x,y-c.y,z-c.z);if(d>150)continue;b.center.set(x,y,z);b.radius=1.2;if(d>30&&!fr.intersectsSphere(b))continue;const L=lots[this.nom[i]];if(!L)continue;const o=i*4,l=L[d<16?0:d<45?1:min(2,L.length-1)];l.ajoute(x,y,z,1,this.q[o],this.q[o+1],this.q[o+2],this.q[o+3],16777215,this.d[i],this.g[i],this.c[i],this.cx[i],this.cy[i],this.cz[i],0)}}
}
let G_DEBRIS=null;

// ===== 60-essaim.js
// L'Essaim : des milliers de fourmis dans des tableaux plats. Elles marchent sur une seule surface, HS, qui contient sol, murs, toits et
// epaves : un mur n'est pour elles qu'une pente tres raide. Sur le beton lisse elles glissent, s'entassent, et l'entassement fait rampe.
const ESP=[
  {n:'ouvriere',nom:'Ouvrière',pv:38,v:10.6,vl:1.5,ra:1.02,lg:1.9,h:1.0,ech:1,deg:15,masse:1.5,prime:.34,morsure:6},
  {n:'soldate',nom:'Soldate',pv:470,v:5.7,vl:.9,ra:2.15,lg:3.1,h:1.75,ech:1,deg:34,masse:16,prime:5,morsure:60,blinde:1},
  {n:'acideuse',nom:'Acideuse',pv:64,v:8.2,vl:1.2,ra:1.15,lg:1.9,h:1.05,ech:1,deg:20,masse:1.9,prime:2,morsure:5,tir:1},
];
const fAut=[],FM=7000,ff=()=>new Float32Array(FM),fX=ff(),fY=ff(),fZ=ff(),fVX=ff(),fVY=ff(),fVZ=ff(),fNX=ff(),fNY=ff(),fNZ=ff(),fCap=ff(),fPh=ff(),fSem=ff(),fEch=ff(),fPV=ff(),fPM=ff(),fT=ff(),fSon=ff(),fBru=ff(),fFeu=ff(),fFeuD=ff(),fAtt=ff(),fRep=ff(),fPre=ff(),fLay=ff(),fMand=ff(),fCourb=ff(),fTet=ff(),fAm=ff(),fOx=ff(),fOz=ff(),fPx=ff(),fPz=ff(),fGx=ff(),fGz=ff(),fGt=ff(),fPar=new Uint8Array(FM),fQ=new Float32Array(FM*4);
const fEsp=new Uint8Array(FM),fEt=new Uint8Array(FM),fCoh=new Int16Array(FM),fMas=new Uint16Array(FM),fMode=new Uint8Array(FM),fSeg=new Uint8Array(FM),fGen=new Uint32Array(FM),fTer=new Uint8Array(FM),fPor=new Uint8Array(FM);
// fMode : 0 marche, 1 vise avant de bondir, 2 mord un ouvrage, 3 tire, 4 tourne autour du joueur
const LISSE=new Uint8Array(MN*MN); // 1 : beton, tole. Rien : roche et terre
const GC=2.5,GN=ceil(512/GC),gDeb=new Int32Array(GN*GN+1),gPos=new Int32Array(GN*GN),gOrd=new Int32Array(FM),gCel=new Int32Array(FM),gcas=(x,z)=>lim(floor((x+256)/GC),0,GN-1)+GN*lim(floor((z+256)/GC),0,GN-1);
// Entassement : densite par case de deux metres, lissee, qui souleve celles qui sont pressees
const PN=256,pNb=new Float32Array(PN*PN),pH=new Float32Array(PN*PN),pCi=new Float32Array(PN*PN),pActif=new Uint8Array(PN*PN);
const lireP=(x,z)=>{let u=(x+256)*.5-.5,v=(z+256)*.5-.5;if(u<0||v<0||u>=PN-1||v>=PN-1)return 0;const i=u|0,j=v|0,k=i+j*PN;u-=i;v-=j;return (pH[k]*(1-u)+pH[k+1]*u)*(1-v)+(pH[k+PN]*(1-u)+pH[k+PN+1]*u)*v};

// ---------- Champs de directions : le temps qu'il faut pour rejoindre un but, cases de quatre metres
const CN4=128,CPAS=4,cel4=(x,z)=>lim(floor((x+256)/4),0,CN4-1)+CN4*lim(floor((z+256)/4),0,CN4-1),peur=new Float32Array(CN4*CN4),brasier=new Float32Array(CN4*CN4),passage=new Float32Array(CN4*CN4*8),VOIS=[[1,0],[1,1],[0,1],[-1,1],[-1,0],[-1,-1],[0,-1],[1,-1]];
// Temps de passage d'une case a chacune de ses voisines : distance, montee, descente, beton
function passages(i0=0,i1=CN4-1,j0=0,j1=CN4-1){
  for(let j=max(0,j0);j<=min(CN4-1,j1);j++)for(let i=max(0,i0);i<=min(CN4-1,i1);i++){const x=-254+i*4,z=-254+j*4,k=(i+j*CN4)*8;
    for(let d=0;d<8;d++){const [a,b]=VOIS[d],l=a&&b?5.657:4;if(i+a<0||j+b<0||i+a>=CN4||j+b>=CN4){passage[k+d]=1e6;continue}
      let h=HS[icm(x,z)],t=l/10;for(let q=1;q<=8;q++){const c=icm(x+a*q*.5,z+b*q*.5),n=HS[c],e=n-h;if(e>.25)t+=LISSE[c]?(e-.25)/1.5*(e>1.6?MUR_DUR:1):e/8;else if(e<-.6)t+=-e/12;h=n}passage[k+d]=t}}}
class Champ{
  constructor(prudence=0,biais=0){this.x=new Float32Array(CN4*CN4);this.z=new Float32Array(CN4*CN4);this.d=new Float32Array(CN4*CN4).fill(1e9);this.D=new Float32Array(CN4*CN4);this.pr=prudence;this.bi=biais;this.buts=[[0,0,0]];this.fini=false}
  *calculer(){
    const N=CN4*CN4,D=this.D.fill(1e9),fait=Champ.fait.fill(0),tas=Champ.tas,cle=Champ.cle;let t=0;
    const pousse=(i,k)=>{let p=t++;while(p>0){const q=p-1>>1;if(cle[q]<=k)break;tas[p]=tas[q];cle[p]=cle[q];p=q}tas[p]=i;cle[p]=k},tire=()=>{const r=tas[0],i=tas[--t],k=cle[t];let p=0;for(;;){let q=p*2+1;if(q>=t)break;if(q+1<t&&cle[q+1]<cle[q])q++;if(cle[q]>=k)break;tas[p]=tas[q];cle[p]=cle[q];p=q}tas[p]=i;cle[p]=k;return r};
    for(const [x,z,w] of this.buts){const c=cel4(x,z);if(w<D[c]){D[c]=w;pousse(c,w)}}let np=0;const pr=this.pr,bi=this.bi;
    while(t){const a=tire();if(fait[a])continue;fait[a]=1;if(++np%1800===0)yield;const i=a%CN4,j=a/CN4|0;
      // On remonte du but vers les departs : le cout est celui du trajet voisine -> case
      let m=1+brasier[a]*6;if(pr)m*=1+min(2,peur[a]*pr);if(bi){const n=gn(i*.13+bi*31.7,j*.13-bi*17.1);m*=1+max(0,n)*1.9}
      for(let v=0;v<8;v++){const x=i+VOIS[v][0],y=j+VOIS[v][1];if(x<0||y<0||x>=CN4||y>=CN4)continue;const b=x+y*CN4;if(fait[b])continue;const d=D[a]+passage[b*8+(v+4&7)]*m;if(d<D[b]){D[b]=d;if(t<Champ.tas.length-1)pousse(b,d)}}}
    yield;this.d.set(D);const X=this.x,Z=this.z;
    for(let j=0;j<CN4;j++){if(j&&j%26===0)yield;for(let i=0;i<CN4;i++){const a=i+j*CN4;let bx=0,bz=0;for(let v=0;v<8;v++){const x=i+VOIS[v][0],y=j+VOIS[v][1];if(x<0||y<0||x>=CN4||y>=CN4)continue;const g=max(0,D[a]-D[x+y*CN4]-passage[a*8+v]*.35)/(v&1?1.414:1);bx+=VOIS[v][0]*g*g*g;bz+=VOIS[v][1]*g*g*g}const l=hypot(bx,bz);if(l>1e-9){X[a]=bx/l;Z[a]=bz/l}else{X[a]=0;Z[a]=0}}}
    this.fini=true;
  }
  tout(){for(const _ of this.calculer());}
  lire(x,z,o){let u=(x+256)/4-.5,v=(z+256)/4-.5;u=lim(u,0,CN4-1.001);v=lim(v,0,CN4-1.001);const i=u|0,j=v|0,k=i+j*CN4;u-=i;v-=j;const A=(1-u)*(1-v),B=u*(1-v),C=(1-u)*v,D=u*v,X=this.x,Z=this.z;o[0]=X[k]*A+X[k+1]*B+X[k+CN4]*C+X[k+CN4+1]*D;o[1]=Z[k]*A+Z[k+1]*B+Z[k+CN4]*C+Z[k+CN4+1]*D;return o}
}
Champ.fait=new Uint8Array(CN4*CN4);Champ.tas=new Int32Array(CN4*CN4*8);Champ.cle=new Float32Array(CN4*CN4*8);

const DIR=[0,0],COHORTES=[];let ici=0;
class Essaim{
  constructor(scene,ombres){
    this.n=0;this.libres=[];this.viv=0;this.tues=0;this.force=1;this.degats=1;this.tic=0;this.crachats=[];this.flaques=[];this.jetons=[];this.maxJetons=3;this.attT=0;this.cadAtt=.8;this.fr=new T.Frustum();this.mp=new T.Matrix4();this.bo=new T.Sphere();
    this.champs=[new Champ(),new Champ(),new Champ(1,1),new Champ(1,2)];this.tour=0;this.enCours=null;this.qual=1.35;this.pActifs=[];this.air=[];this.pres=0;this.densite=0;
    this.qF=ESP.map(()=>1);const P=[[34,240,1500,3800,5200],[5,20,80,200,220],[4,20,90,240,300]];this.lots=ESP.map((E,e)=>M[E.n]?P[e].map((n,l)=>new LotFourmi(scene,ombres,E.n,l,n)):null);this.lo=ESP.map((E,e)=>M[E.n]?[new LotFourmi(scene,ombres,E.n,2,e?30:150,true),new LotFourmi(scene,ombres,E.n,3,e?120:1500,true)]:null);
  }
  vider(){fEt.fill(0);fPor.fill(0);this.n=0;this.libres.length=0;this.viv=0;this.tues=0;this.crachats.length=0;this.flaques.length=0;this.jetons.length=0;pH.fill(0);pNb.fill(0);pCi.fill(0);pActif.fill(0);this.pActifs.length=0;this.enCours=null;this.tour=0;this.air.length=0;this.attT=0;PROIES.fill(0);peur.fill(0);brasier.fill(0);COHORTES.length=0}
  naitre(e,x,z,coh=0,o={}){
    let i=this.libres.pop();if(i===undefined){if(this.n>=FM)return -1;i=this.n++}const E=ESP[e];
    fEsp[i]=e;fEt[i]=1;fX[i]=x;fZ[i]=z;fY[i]=o.y??praticable(x,z);fVX[i]=fVY[i]=fVZ[i]=fSon[i]=fBru[i]=fFeu[i]=fFeuD[i]=fAtt[i]=fPre[i]=fLay[i]=fMand[i]=fCourb[i]=fTet[i]=fAm[i]=0;fNX[i]=fNZ[i]=0;fNY[i]=1;fSem[i]=random();
    fEch[i]=E.ech*(e===1?hasard(.92,1.1):hasard(.84,1.16));fPM[i]=fPV[i]=E.pv*this.force*(.8+.4*random());fCap[i]=o.cap??atan2(-x,-z);fPh[i]=random();fT[i]=0;fRep[i]=hasard(.2,1.6);fCoh[i]=coh;fMas[i]=0;fMode[i]=0;fSeg[i]=0;fOx[i]=o.ox??0;fOz[i]=o.oz??0;fGen[i]++;fTer[i]=0;fGt[i]=0;fGx[i]=x;fGz[i]=z;fPar[i]=0;fPor[i]=0;
    fQ[i*4]=fQ[i*4+1]=fQ[i*4+2]=0;fQ[i*4+3]=1;this.viv++;const c=COHORTES[coh];if(c)c.n++;return i;
  }
  ranger(){
    gDeb.fill(0);const n=this.n,A=this.air;let v=0;A.length=0;for(let i=0;i<n;i++){const e=fEt[i];if(e!==1){gCel[i]=-1;if(e===2||e===5){A.push(i);v++}continue}const c=gCel[i]=gcas(fX[i],fZ[i]);gDeb[c+1]++;v++}
    for(let c=0;c<GN*GN;c++)gDeb[c+1]+=gDeb[c];gPos.set(gDeb.subarray(0,GN*GN));for(let i=0;i<n;i++)if(gCel[i]>=0)gOrd[gPos[gCel[i]]++]=i;this.viv=v;
  }
  autour(x,z,R,f){const a=lim(floor((x-R+256)/GC),0,GN-1),b=lim(floor((x+R+256)/GC),0,GN-1),c=lim(floor((z-R+256)/GC),0,GN-1),d=lim(floor((z+R+256)/GC),0,GN-1),R2=R*R;for(let j=c;j<=d;j++)for(let k=gDeb[a+j*GN],e=gDeb[b+j*GN+1];k<e;k++){const i=gOrd[k];if(fEt[i]!==1)continue;const u=fX[i]-x,v=fZ[i]-z,r=u*u+v*v;if(r<R2)f(i,r)}}
  plusProche(x,y,z,R,filtre){let m=-1,b=R*R;this.autour(x,z,R,(i,r)=>{const q=r+(fY[i]-y)**2*.6;if(q<b&&(!filtre||filtre(i))){b=q;m=i}});return m}
  vivante(i,g){return i>=0?(fEt[i]===1||fEt[i]===2)&&(g===undefined||fGen[i]===g):i<=-10&&!!GEANTS[-10-i]?.vif}
  centre(i,o=new V3()){if(i<0)return GEANTS[-10-i]?.centre(o)||o.set(0,-99,0);const h=ESP[fEsp[i]].h*fEch[i];return o.set(fX[i]+fNX[i]*h,fY[i]+fNY[i]*h,fZ[i]+fNZ[i]*h)}
  // La pression : la ou elles sont trop nombreuses, un volume de corps se forme et porte celles du dessus
  foule(dt){
    const A=this.pActifs;for(const c of A)pNb[c]=0;const B=[];for(let i=0;i<this.n;i++){if(fEt[i]!==1)continue;const c=lim(floor((fX[i]+256)*.5),1,PN-2)+PN*lim(floor((fZ[i]+256)*.5),1,PN-2);pNb[c]+=fEsp[i]===1?3.2:1;if(!pActif[c]){pActif[c]=1;A.push(c)}}
    const m=vers(3.2,dt),d=vers(2.4,dt);let L=0;for(const c of A){const b=(pNb[c]*2+pNb[c-1]+pNb[c+1]+pNb[c-PN]+pNb[c+PN]+.5*(pNb[c-1-PN]+pNb[c+1-PN]+pNb[c-1+PN]+pNb[c+1+PN]))/8;pCi[c]=min(4.4,max(0,b-1.15)*.66)}
    let k=0;for(const c of A){const v=(pCi[c]*2+pCi[c-1]+pCi[c+1]+pCi[c-PN]+pCi[c+PN])/6;pH[c]+=(v-pH[c])*(v>pH[c]?m:d);if(pNb[c]>0||pH[c]>.02){A[k++]=c;continue}pH[c]=0;pCi[c]=0;pActif[c]=0}A.length=k;
  }
  tranche(J){ // les champs se refont en continu, un morceau par image
    if(!this.enCours){const o=[0,1,0,2,0,3],k=o[this.tour++%o.length],c=this.champs[k];if(k===0)c.buts=[[J.p.x,J.p.z,0]];else c.buts=this.butsFort?.()||[[0,0,0]];this.enCours=c.calculer()}
    if(this.enCours.next().done)this.enCours=null;
    const f=exp(-dtG*.0866);for(let q=0;q<4;q++){const s=(this.tic*4+q)%64;for(let c=s;c<peur.length;c+=64){peur[c]*=f**16;brasier[c]=max(0,brasier[c]-dtG*16*.45)}}
  }
  // ---------- Un pas de vie
  maj(dt,J){
    this.tic++;this.attT-=dt;this.ranger();this.foule(dt);this.tranche(J);const jx=J.p.x,jy=J.p.y,jz=J.p.z,vif=!J.mort,TP=U.temps.value,n9=vers(11,dt),el=vers(5.5,dt);let pres=0,pj=1e9,mur=0;
    for(let q=this.jetons.length-1;q>=0;q--){const [i,g]=this.jetons[q];if(fGen[i]!==g||fEt[i]===0||fEt[i]===3||fMode[i]!==1&&fEt[i]!==2)this.jetons.splice(q,1)}
    for(const c of COHORTES)if(c){c.cx=c.cz=c.k=0;c.av=1e9}
    for(let i=0;i<this.n;i++){
      const et=fEt[i];if(!et)continue;
      if(et===3||et===2){this.enAir(i,dt,J);continue}if(et!==1)continue;
      const e=fEsp[i],E=ESP[e],s=fEch[i];let x=fX[i],z=fZ[i],y=fY[i];fT[i]+=dt;fRep[i]-=dt;
      if(fFeu[i]>0){fFeu[i]-=dt;fBru[i]=min(.9,fBru[i]+dt*.55);fPV[i]-=fFeuD[i]*dt;if(random()<dt*6)G_FX.p(FEU,x+autour0(.6),y+E.h*s,z+autour0(.6),autour0(.5),2.6,autour0(.5),hasard(.4,.7),.3*s,.9*s,2.2,.8,.16,.8,1,-2);if(fPV[i]<=0){/* Morte de ses brulures : l'arme qui l'a allumee garde la prise */const u=G_ARMES.auteur;G_ARMES.auteur=fAut[i]||null;this.mourir(i,{genre:'feu',par:[undefined,'tour','poste'][fPar[i]]});G_ARMES.auteur=u;continue}}
      const c=COHORTES[fCoh[i]],qx=jx-x,qz=jz-z,dj=hypot(qx,qz)||1,dyj=jy-y;if(dj<pj)pj=dj;if(dj<60)pres+=1/(1+dj*dj/160);
      let ux=0,uz=0,v=E.v*(.86+fSem[i]*.28),mode=0,veut=1;const vie=fPV[i]/fPM[i];if(vie<.45)v*=.72;let pattes=fMas[i]&63;if(pattes){let k=0;for(;pattes;pattes&=pattes-1)k++;v*=1-.13*k}
      // ----- Ou aller
      const chasse=vif&&!E.tir&&!fPor[i]&&(dj<(c?.vue??30))&&(!c||c.mode!=='attente'||dj<14&&G_P?.phase!=='camp');
      if(E.tir&&this.tirer(i,E,c,J,dj,dt)){mode=3;veut=0;ux=qx/dj;uz=qz/dj}
      else if(chasse&&dj<13&&abs(dyj)<4.2){ux=qx/dj;uz=qz/dj;
        if(fMode[i]===1){veut=0;mode=1;fAtt[i]-=dt;fMand[i]+=(1-fMand[i])*vers(16,dt);if(fAtt[i]<=0){this.bondir(i,J);continue}}
        else if(e===1){if(dj<4.6*s){veut=0;mode=2;this.broyer(i,E,J,dt,dj)}}
        else if(dj<8.5&&fRep[i]<0&&fSon[i]<=0&&this.attT<=0&&this.jetons.length<this.maxJetons&&!J.intouchable){this.attT=this.cadAtt*hasard(.7,1.3);fMode[i]=1;mode=1;veut=0;fAtt[i]=hasard(.26,.42);this.jetons.push([i,fGen[i]]);G_SON?.a('mandibules',x,y,z,.7)}
        else if(dj<7.2){const t=fSem[i]<.5?1:-1,r=(dj-5.6)*.35;const a=ux*r-uz*t,b=uz*r+ux*t,l=hypot(a,b)||1;ux=a/l;uz=b/l;v*=.62;mode=4}}
      else if(chasse&&dyj>4.2&&dj<6.5&&!E.tir&&G_FORT.surTour(J.p)){ux=qx/dj;uz=qz/dj;if(dj<4.4){veut=0;mode=2;this.ronger(i,E,x+ux*.6,z+uz*.6,dt)}}
      else if(chasse&&(!c||c.mode!=='piste'||dj<20)){this.champs[0].lire(x,z,DIR);ux=DIR[0];uz=DIR[1];if(dj<26&&abs(dyj)<2.5){ux=mix(ux,qx/dj,.6);uz=mix(uz,qz/dj,.6)}}
      // Tranquille : elle flaire autour d'elle, change de place, s'arrete. Quand la troupe guette, toutes regardent la foreuse
      else if(c&&c.mode==='attente'){const a=c.px+fOx[i]-x,b=c.pz+fOz[i]-z,l=hypot(a,b);if(l>1.3){ux=a/l;uz=b/l;v=min(v,((c.al||2)+.5+l*.16)*(.8+.4*fSem[i])*min(1,.4+l*.25))}else{veut=0;const w=angle((c.guet?atan2(-x,-z):fCap[i]+1.1*sin(TP*.31+fSem[i]*60))-fCap[i]);ux=sin(fCap[i]+w*.12);uz=cos(fCap[i]+w*.12);if(c.guet)fTet[i]+=(-.34+.10*sin(TP*2.3+fSem[i]*40)-fTet[i])*vers(6,dt)}
        if(fRep[i]<0&&!c.guet){fRep[i]=hasard(2.2,7);const r=sqrt(random())*(c.ray||5),q=random()*TAU;const X=cos(q)*r,Z=sin(q)*r,m=sol((x+c.px+X)*.5,(z+c.pz+Z)*.5),h=sol(c.px+X,c.pz+Z);/* Pas de promenade au bord d une falaise */if(praticable(c.px+X,c.pz+Z)<h+1.5&&abs(h-y)<3&&abs(m-y)<2.5&&normaleDe(H,c.px+X,c.pz+Z,T1,2).y>.8){fOx[i]=X;fOz[i]=Z}}}
      else if(c&&c.mode==='piste'){const P=c.piste,g=fSeg[i],p=P[min(g,P.length-1)],a=p[0]+fOx[i]*(p[2]??1)-x,b=p[1]+fOz[i]*(p[2]??1)-z,l=hypot(a,b)||1;ux=a/l;uz=b/l;if(l<(p[3]??7)){if(g<P.length-1)fSeg[i]++;else fCoh[i]=c.suite??fCoh[i]}v*=c.vit??1.12}
      else{const h=this.champs[c?.champ??1];h.lire(x,z,DIR);ux=DIR[0];uz=DIR[1];const d=hypot(x,z);if(c&&d>42){const w=(fSem[i]-.5)*1.5*rampe(d,46,96)*(1-.65*rampe(d,150,195))+sin(TP*.8+fSem[i]*47)*.20,a=cos(w),b=sin(w),t=ux*a-uz*b;uz=ux*b+uz*a;ux=t}v*=c?.vit??1}
      if(mode===0&&!E.tir&&dj>5){let pr=PROIES[ici=cel4(x,z)]||PROIES[ici+1]||PROIES[ici-1]||PROIES[ici+CN4]||PROIES[ici-CN4];if(pr){const bd=pr>219,ro=pr>199,q=bd?G_BAUDETS.L[pr-220]:ro?G_ROBOTS.L[pr-200]:G_TOURS.L[pr-1];if(q&&q.pv>0&&abs(q.y-y)<2.6&&!fPor[i]){const a=q.x-x,b=q.z-z,l=hypot(a,b)||1;if(l<(bd?8:ro?9:7)){ux=a/l;uz=b/l;if(l<(bd?1.5:ro?3.4:2.4)+E.lg*.5*s){veut=0;mode=2;fTer[i]=1;fPx[i]=q.x;fPz[i]=q.z;fMand[i]+=((fRep[i]<.25?1:.15)-fMand[i])*vers(14,dt);if(fRep[i]<0){fRep[i]=hasard(.7,1.2);ro?q.blesser(E.deg*this.degats*.6):G_TOURS.blesser(pr-1,E.deg*this.degats*.55,x,z)}}}}}if(mode!==2)fTer[i]=0}
      const lu=hypot(ux,uz);if(lu>1e-4){ux/=lu;uz/=lu}else{veut=0;/* Arrivee sur ce qu'elle cherchait : elle le devore, meme perchee dessus */if(mode===0&&!E.tir&&LISSE[icm(x,z)]){mode=2;fTer[i]=1;fPx[i]=x+sin(fCap[i]);fPz[i]=z+cos(fCap[i]);this.ronger(i,E,x+sin(fCap[i])*.4,z+cos(fCap[i])*.4,dt)}}
      if(fSon[i]>0){fSon[i]-=dt;veut=0;fMode[i]=0}else fMode[i]=mode;
      if(c){c.cx+=x;c.cz+=z;c.k++;const d=hypot(x,z);if(d<c.av)c.av=d}
      // ----- La surface sous les pattes et devant la tete
      const a=.55*s,la=fLay[i],h0=lireG(HS,x,z)+lireP(x,z)*la,xa=x+ux*a,za=z+uz*a,h1=lireG(HS,xa,za)+lireP(xa,za)*la,k=(h1-max(h0,y-.3))/a,ci=icm(xa,za),li=LISSE[ci]||LISSE[icm(x,z)];let vh=v*veut;/* Au repos, elle ne s avance pas dans le vide : elle change d avis */if(c&&c.mode==='attente'&&(k<-1||k>1.6)&&mode===0){vh=0;fRep[i]=min(fRep[i],.3);if(k<-1){fOx[i]=x-ux*2-c.px;fOz[i]=z-uz*2-c.pz}}
      if(k>.35){if(li&&k>1.2){vh=min(vh,E.vl*(1+la*1.4)/k);fPre[i]=min(1,fPre[i]+dt*2.2);mur++;/* une soldate reste devant le mur et l'enfonce, puis finit par passer : bloquee pour de bon, la bataille ne finirait pas */if(k>2){this.ronger(i,E,xa,za,dt);if(e===1)vh*=.28}}else vh=vh*.88/sqrt(1+k*k)}else if(k<-.35)vh=vh*1.08/sqrt(1+k*k*.8);{const q=MEUBLE[icm(x,z)];if(q)vh*=q>1?.20:.55}
      fVX[i]+=(ux*vh-fVX[i])*el;fVZ[i]+=(uz*vh-fVZ[i])*el;
      // ----- Ecartement : elles se frolent, se poussent, et cedent quand elles sont pressees
      let sx=0,sz=0,nv=0;const r0=E.ra*s*(1-.42*fPre[i]),gi=lim(floor((x+256)/GC),1,GN-2),gj=lim(floor((z+256)/GC),1,GN-2),po=e===1?2:1;
      for(let b=max(0,gj-po);b<=min(GN-1,gj+po);b++){const k0=gDeb[max(0,gi-po)+b*GN],k1=gDeb[min(GN-1,gi+po)+1+b*GN],kn=k1-k0;if(!kn)continue;const de=(i*7+this.tic)%kn;for(let q=0;q<kn&&q<16;q++){const o=gOrd[k0+(q+de)%kn];if(o===i)continue;const dx=x-fX[o],dz=z-fZ[o],R=r0+ESP[fEsp[o]].ra*fEch[o]*(1-.42*fPre[o]),d2=dx*dx+dz*dz;if(d2>=R*R)continue;const l=sqrt(d2),w=(R-l)*min(1.8,ESP[fEsp[o]].masse/E.masse);if(l>.03){sx+=dx/l*w;sz+=dz/l*w}else{const g=fSem[i]*TAU;sx+=cos(g)*w;sz+=sin(g)*w}nv++}}
      const fk=min(.5,dt*13)/max(1,nv*.36),mk=.40*min(1,dt*60);sx=lim(sx*fk*3,-mk,mk);sz=lim(sz*fk*3,-mk,mk);
      const ox=x,oz=z;x=lim(x+fVX[i]*dt+sx,-250,250);z=lim(z+fVZ[i]*dt+sz,-250,250);
      // Au repos, une bousculade ne la fait pas grimper a la paroi
      if(c&&c.mode==='attente'&&abs(lireG(HS,x,z)-lireG(HS,ox,oz))>.9){x=ox;z=oz}
      // Pressee et bloquee : elle monte sur les autres
      const fait=hypot(x-ox,z-oz)/max(dt,1e-4),bloque=veut&&v>2&&fait<v*.45&&nv>1;fPre[i]=lim(fPre[i]+(bloque?1.6:-1.1)*dt,0,1);fLay[i]=lim(la+((nv>1?.9*fPre[i]+.10:0)-(nv<2?1.4:.18))*dt*(.6+fSem[i]),0,1);
      const hs=lireG(HS,x,z)+lireP(x,z)*fLay[i];
      if(y>hs+1.1&&!(k<-1.2)){fEt[i]=2;fVY[i]=0;fSon[i]=max(fSon[i],.15);fX[i]=x;fZ[i]=z;continue}
      y=hs>y?min(hs,y+15*dt):max(hs,y-16*dt);fX[i]=x;fZ[i]=z;fY[i]=y;
      // ----- Assiette du corps : la pente reelle, et le desordre du tas
      if(dj<80||(i+this.tic&3)===0){const b=.62*s,kn=dj<80?n9:vers(11,dt*4),gx=(lireG(HS,x-b,z)-lireG(HS,x+b,z))/(2*b),gz=(lireG(HS,x,z-b)-lireG(HS,x,z+b))/(2*b),t=lireP(x,z)*fLay[i]>.25?.5*fPre[i]:0;let nx=gx+t*sin(fSem[i]*91+TP*2.1),ny=1,nz=gz+t*cos(fSem[i]*57+TP*1.7);const l=1/sqrt(nx*nx+1+nz*nz);fNX[i]+=(nx*l-fNX[i])*kn;fNY[i]+=(l-fNY[i])*kn;fNZ[i]+=(nz*l-fNZ[i])*kn;const m=1/(hypot(fNX[i],fNY[i],fNZ[i])||1);fNX[i]*=m;fNY[i]*=m;fNZ[i]*=m}
      const vx=(x-ox)/max(dt,1e-4),vz=(z-oz)/max(dt,1e-4),vit=sqrt(vx*vx+vz*vz),kp=abs(k)>.35?sqrt(1+min(k*k,60)):1,w3=min(v*1.2,vit*kp);
      const cv=mode===1||mode===2||mode===3||mode===4?atan2(mode===2&&fTer[i]?fPx[i]-x:qx,mode===2&&fTer[i]?fPz[i]-z:qz):vit>.8||veut?atan2(ux,uz):fCap[i];fCap[i]+=lim(angle(cv-fCap[i]),-9*dt,9*dt);
      fPh[i]=(fPh[i]+w3*dt*.60/(1.55*s))%1;fAm[i]+=(min(1,w3/5.5)-fAm[i])*vers(12,dt);
      if(mode!==1&&mode!==2)fMand[i]+=((dj<16?.35+.25*sin(TP*7+i):.08)-fMand[i])*vers(5,dt);if(mode!==3)fCourb[i]+=(0-fCourb[i])*vers(6,dt);fTet[i]+=((mode===1?-.28:mode===2?.12*sin(TP*16+i):0)-fTet[i])*vers(12,dt);
      if(fPre[i]<.2&&random()<dt*.6)G_TERRAIN.marques.poser(x,z,1.5*s,0,0,0,.022);
    }
    this.pres=pres;this.proche=pj;this.mur=mur;for(const c of COHORTES)if(c&&c.k){c.cx/=c.k;c.cz/=c.k;c.n=c.k}else if(c)c.n=0;this.cracher(dt,J);
  }
  // Le bond : trajectoire tendue vers la ou le joueur sera
  bondir(i,J){const s=fEch[i],x=fX[i],z=fZ[i],d=hypot(J.p.x-x,J.p.z-z),t=lim(d/19,.22,.55),tx=J.p.x+J.v.x*t*.75-x,tz=J.p.z+J.v.z*t*.75-z,l=hypot(tx,tz)||1,w=min(22,l/t);fEt[i]=2;fMode[i]=1;fVX[i]=tx/l*w;fVZ[i]=tz/l*w;fVY[i]=(J.p.y+.7-fY[i])/t+.5*22*t;fY[i]+=.25;fCap[i]=atan2(tx,tz);fRep[i]=hasard(1.6,3.4);fAtt[i]=0;fT[i]=0;G_SON?.a('bond',x,fY[i],z,.9)}
  enAir(i,dt,J){
    const mort=fEt[i]===3,E=ESP[fEsp[i]],s=fEch[i];fT[i]+=dt;fVY[i]-=22*dt;let x=fX[i]=lim(fX[i]+fVX[i]*dt,-252,252),z=fZ[i]=lim(fZ[i]+fVZ[i]*dt,-252,252);fY[i]+=fVY[i]*dt;const y=lireG(HS,x,z)+lireP(x,z)*.8;
    if(mort){const w=(fT[i]<2.4?1:0)*dt;tournerQ(i,fNX[i],fNY[i],fNZ[i],fSon[i]*w);fVX[i]*=1-dt*.25;fVZ[i]*=1-dt*.25;
      if(fY[i]<=y+.1){fY[i]=y+.1;if(fVY[i]<-6){G_SON?.a('chute_corps',x,y,z,lim(-fVY[i]*.05,.2,1)*E.masse**.3);G_TERRAIN.marques.poser(x,z,hasard(.9,1.6)*s*E.ra,0,.8);fVY[i]*=-.24;fVX[i]*=.5;fVZ[i]*=.5;fSon[i]*=.5}else{G_CADAVRES.poser(i);fEt[i]=0;this.libres.push(i)}}return}
    // Vivante en l'air : bond ou projection
    if(fMode[i]===1){const a=J.p.x-x,b=J.p.y+1.1-fY[i]-E.h*s*.6,c=J.p.z-z;if(fT[i]>.05&&a*a+b*b*.6+c*c<(2.1*s)**2&&!J.mort){fMode[i]=0;if(J.saisir(i))return;J.blesser(E.deg*this.degats,x,z,5);G_SON?.a('impact_chair',x,fY[i],z,.9);fVX[i]*=-.35;fVZ[i]*=-.35;fVY[i]=4}}
    const w=hypot(fVX[i],fVZ[i]);if(w>1){const k=vers(8,dt),l=1/hypot(w,fVY[i]);fNX[i]+=(-fVX[i]*fVY[i]*l/w*.8-fNX[i])*k;fNZ[i]+=(-fVZ[i]*fVY[i]*l/w*.8-fNZ[i])*k;fNY[i]+=(.8-fNY[i])*k}fMand[i]+=(1-fMand[i])*vers(14,dt);fPh[i]=(fPh[i]+dt*3)%1;
    if(fY[i]<=y){fY[i]=y;if(fVY[i]<-17&&fMode[i]!==1){fPV[i]-=(-fVY[i]-15)*4;if(fPV[i]<=0){this.mourir(i,{genre:'chute'});return}}fVY[i]=0;fEt[i]=1;fMode[i]=0;for(let k=0;k<2;k++)G_FX.p(FUMEE,x,y+.2,z,autour0(3),.6,autour0(3),.8,.3,1.4,.40,.34,.27,.4,2.5,0,0,1)}
  }
  broyer(i,E,J,dt,dj){fMand[i]+=((fRep[i]<.35?1:.1)-fMand[i])*vers(14,dt);if(fRep[i]<0){fRep[i]=hasard(1.1,1.7);G_SON?.a('mandibules',fX[i],fY[i],fZ[i],1.2);if(dj<4.9*fEch[i]&&abs(J.p.y-fY[i])<3){if(!J.saisir(i))J.blesser(E.deg*this.degats,fX[i],fZ[i],15)}}}
  ronger(i,E,x,z,dt){if(fRep[i]>0)return;fRep[i]=fEsp[i]===1?hasard(.5,.9):hasard(.7,1.4);fMand[i]=1;G_FORT?.mordre(x,z,E.morsure*this.degats*(fEsp[i]===1?2:1),fX[i],fZ[i],fEsp[i])}
  // L'acideuse s'arrete a bonne distance, replie l'abdomen sous elle et vise en cloche
  tirer(i,E,c,J,dj,dt){
    const D=hypot(fX[i],fZ[i]),por=(62+fSem[i]*16)*max(.2,1-.05*max(0,(G_CERVEAU?.tH||0)-5));const di=min(dj,D+12);
    // Prepare le tir pendant 1,15 s, crache, puis recupere sur place
    if(fMode[i]===3&&fAtt[i]>0&&fSon[i]<=0){fAtt[i]-=dt;fCourb[i]+=(1-fCourb[i])*vers(5,dt);fTet[i]+=(-.3-fTet[i])*vers(5,dt);if(fAtt[i]<=0){this.cracherDe(i,E,J,dj);fRep[i]=hasard(3.4,5.6);fAtt[i]=0}return true}
    if(di>por||c?.mode==='attente'||fSon[i]>0)return false;if(fRep[i]<0){fAtt[i]=1.15;return true}fCourb[i]+=(0-fCourb[i])*vers(3,dt);return di<por-6;
  }
  // Deux a quatre jets visent le joueur a la fois, selon la difficulte. Les autres tombent sur la base
  cracherDe(i,E,J,dj){
    const s=fEch[i],sc=sin(fCap[i]),cc=cos(fCap[i]),p=new V3(fX[i]+sc*1.4*s,fY[i]+.9*s,fZ[i]+cc*1.4*s),jo=dj<82&&!J.mort&&this.crachats.reduce((a,c)=>a+(c.jo?1:0),0)<2+(G_P?.d||0),ou=jo?null:choix(G_TOURS.L.length?G_TOURS.L:[{x:0,z:4}]),tx0=jo?J.p.x:ou.x,tz0=jo?J.p.z:ou.z,d=hypot(tx0-p.x,tz0-p.z),t=max(1.25,d/30),e=1.2+d*.045,tx=tx0+(jo?J.v.x*t*.55:0)+autour0(e),tz=tz0+(jo?J.v.z*t*.55:0)+autour0(e),ty=praticable(tx,tz);
    this.crachats.push({p,v:new V3((tx-p.x)/t,(ty-p.y)/t+.5*16*t,(tz-p.z)/t),d:E.deg*this.degats,t:0,jo});G_SON?.a('crachat',p.x,p.y,p.z,1);for(let k=0;k<8;k++)G_FX.p(FUMEE,p.x,p.y,p.z,sc*hasard(2,6)+autour0(1),hasard(2,6),cc*hasard(2,6)+autour0(1),.7,.2,1.1,.30,.36,.04,.6,2);
  }
  cracher(dt,J){
    for(let k=this.crachats.length-1;k>=0;k--){const c=this.crachats[k];c.t+=dt;c.v.y-=16*dt;c.p.addScaledVector(c.v,dt);if(random()<dt*90)G_FX.p(GOUTTE,c.p.x+autour0(.2),c.p.y+autour0(.2),c.p.z+autour0(.2),c.v.x*.5+autour0(1),c.v.y*.5,c.v.z*.5+autour0(1),hasard(.4,.8),hasard(.10,.24),.03,.36,.50,.05,1,.3,14,.012);if(random()<dt*24)G_FX.p(FUMEE,c.p.x,c.p.y,c.p.z,autour0(.5),.2,autour0(.5),1.1,.3,1.2,.24,.31,.05,.35,1);G_FX.p(HALO,c.p.x,c.p.y,c.p.z,0,0,0,.05,.55,.5,.10,.15,.012,1);
      if(c.p.y<praticable(c.p.x,c.p.z)+.25||c.t>12){const {x,z}=c.p,y=praticable(x,z)+.2,d=J.p.distanceTo(c.p);G_FX.acide(x,y,z,2.6,d);G_SON?.a('acide_impact',x,y,z,1.1);if(d<3.6)J.blesser(c.d*(1-d/6),x,z,3,'acide');G_FORT?.zone(x,y,z,3.2,c.d*2.2,'acide');G_TERRAIN.marques.poser(x,z,3.1,.25,.2,1);this.flaques.push({x,y,z,r:2.7,t:hasard(6,9)});if(this.flaques.length>40)this.flaques.shift();this.crachats.splice(k,1)}}
    let dans=0;for(let k=this.flaques.length-1;k>=0;k--){const f=this.flaques[k];f.t-=dt;if(random()<dt*9)G_FX.p(FUMEE,f.x+autour0(f.r*.7),f.y+.1,f.z+autour0(f.r*.7),0,hasard(.5,1.4),0,hasard(1,2),.3,1.3,.24,.30,.05,.35,1);if(hypot(J.p.x-f.x,J.p.z-f.z)<f.r&&abs(J.p.y-f.y)<1.2&&!J.mort&&!dans++)J.brulerAcide(dt);if(f.t<0)this.flaques.splice(k,1)}
  }
  // ---------- Tirs et degats
  // Rayon contre les corps allonges ; renvoie [distance, indice] dans l'ordre, mx au plus
  ligne(a,d,L,ep=0,mx=1){
    const R=[],vu=new Set(),dh=hypot(d.x,d.z);let c0=-1;const pas=GC*.8/max(dh,.05);
    for(let t=0;t<=L;t+=pas){const x=a.x+d.x*t,z=a.z+d.z*t;if(x<-256||z<-256||x>256||z>256)break;const c=gcas(x,z);if(c===c0)continue;c0=c;const ci=c%GN,cj=c/GN|0;
      for(let j=max(0,cj-1);j<=min(GN-1,cj+1);j++){const u=max(0,ci-1),v=min(GN-1,ci+1);for(let k=gDeb[u+j*GN],e=gDeb[v+j*GN+1];k<e;k++){const i=gOrd[k];if(fEt[i]!==1||vu.has(i))continue;const t=this.touche(i,a,d,L,ep);if(t>=0){vu.add(i);R.push([t,i])}}}
      if(R.length>=mx+5&&R.length>mx*1.5)break}
    for(const i of this.air)if((fEt[i]===2||fEt[i]===5)&&!vu.has(i)){const t=this.touche(i,a,d,L,ep);if(t>=0)R.push([t,i])}
    GEANTS.forEach((g,k)=>{if(g.vif){const t=g.ligne(a,d,L,ep);if(t>=0)R.push([t,-10-k])}});R.sort((u,v)=>u[0]-v[0]);if(R.length>mx)R.length=mx;return R;
  }
  touche(i,a,d,L,ep){
    const E=ESP[fEsp[i]],s=fEch[i],r=E.ra*s*.74+ep,h=E.h*s,sc=sin(fCap[i]),cc=cos(fCap[i]),nx=fNX[i],ny=fNY[i],nz=fNZ[i],pf=sc*nx+cc*nz;let fx=sc-nx*pf,fy=-ny*pf,fz=cc-nz*pf;const lf=1/(hypot(fx,fy,fz)||1);fx*=lf;fy*=lf;fz*=lf;
    let ox=fX[i]+nx*h-a.x,oy=fY[i]+ny*h-a.y,oz=fZ[i]+nz*h-a.z;const lg=E.lg*s,bb=d.x*fx+d.y*fy+d.z*fz,dn=1-bb*bb,w=ox*fx+oy*fy+oz*fz,q0=ox*d.x+oy*d.y+oz*d.z,s0=dn<.02?0:lim((bb*q0-w)/dn,-lg,lg);ox+=fx*s0;oy+=fy*s0;oz+=fz*s0;
    const p=ox*d.x+oy*d.y+oz*d.z;if(p<0||p>L+r)return -1;const q=ox*ox+oy*oy+oz*oz-p*p;if(q>r*r)return -1;this.ou=s0/lg;return max(0,p-sqrt(r*r-q));
  }
  // o : dx dy dz sens du coup, pousse, haut, genre (balle, plomb, souffle, feu, arc, rail), feu, sonne, par
  blesser(i,d,o={}){
    if(G_P?.phase==='camp'&&G_P.etat==='jeu')G_P.lancerIci('Tu as ouvert le feu');
    if(i<0)return GEANTS[-10-i]?.blesser(d,o)||0;const et=fEt[i];if(et!==1&&et!==2&&et!==5||fPor[i]&&o.par)return 0;if(et===5&&d<1e5)return 0;const e=fEsp[i],E=ESP[e],s=fEch[i];
    if(E.blinde&&o.dx!==undefined&&o.genre!=='feu'&&o.genre!=='arc'&&o.genre!=='rail'){const f=-(sin(fCap[i])*o.dx+cos(fCap[i])*o.dz);if(f>.45&&fPV[i]>fPM[i]*.5){d*=o.genre==='souffle'?.8:min(1,.32*(o.brise?o.brise*1.9:1));if(o.genre!=='souffle'&&random()<.5){const x=fX[i]+sin(fCap[i])*3.2*s,z=fZ[i]+cos(fCap[i])*3.2*s;for(let k=0;k<4;k++)G_FX.p(ETINCELLE,x,fY[i]+1.7*s,z,autour0(9),hasard(2,10),autour0(9),.35,.05,.02,3.4,2.4,1.1,1,1,14,.035);G_SON?.a('ricochet',x,fY[i]+1,z,.8)}}}
    const av=fPV[i];fPV[i]-=d;{const c=COHORTES[fCoh[i]];if(c?.mode==='attente')c.touche=1}
    // La plaque de tete cede a mi-vie : eclats, claquement, et la bete est a nu
    if(E.blinde&&av>fPM[i]*.5&&fPV[i]<=fPM[i]*.5&&fPV[i]>0){const x=fX[i]+sin(fCap[i])*2.6*s,z=fZ[i]+cos(fCap[i])*2.6*s,y=fY[i]+2.1*s;for(let k=0;k<16;k++)G_FX.p(DEBRIS,x,y,z,-(o.dx||0)*hasard(2,8)+autour0(6),hasard(3,11),-(o.dz||0)*hasard(2,8)+autour0(6),hasard(1,2),hasard(.12,.42),.08,.055,.048,.042,1,.15,21,0,1);G_FX.sucs(x,y,z,-(o.dx||0),.6,-(o.dz||0),1.6,1.8);G_SON?.a('craque',x,y,z,1.8,.7);G_SON?.a('soldate_cri',x,y,z,1);fSon[i]=max(fSon[i],.55);if(!(fMas[i]>>10&1)){fMas[i]|=1<<10;G_MORCEAUX.ant(i,10,o)}}
    const p=(o.pousse||0)/E.masse;if(p){fVX[i]+=(o.dx||0)*p;fVZ[i]+=(o.dz||0)*p;if(p>5&&et===1&&fPV[i]>0){fEt[i]=2;fMode[i]=0;fVY[i]=min(14,(o.haut||p*.4));fY[i]+=.2;fT[i]=0;fSon[i]=max(fSon[i],.5+random()*.6)}else if(p>1.2)fSon[i]=max(fSon[i],min(.5,p*.09))}
    if(o.sonne)fSon[i]=max(fSon[i],o.sonne/(E.masse>8?3:1));if(o.feu){fFeu[i]=max(fFeu[i],o.feu);fFeuD[i]=max(fFeuD[i],o.feuD||8);fPar[i]=o.par==='poste'?2:o.par?1:0;fAut[i]=o.par&&o.par!=='poste'?null:G_ARMES.auteur||G_ARMES.a?.id}
    if(fPV[i]>0){const r=1-fPV[i]/fPM[i];if(o.genre==='balle'&&SONS.chitine)G_SON?.a('chitine',fX[i],fY[i]+.8,fZ[i],.8);if(r>.38&&random()<.45&&o.genre!=='feu')this.arracher(i,o,E.masse>8?.3:1);return 0}
    this.mourir(i,o);return 1;
  }
  // Une patte, une antenne ou une mandibule part ; la bete penche du cote perdu
  arracher(i,o,pr=1){if(random()>pr)return;const L=[];for(const b of [0,1,2,3,4,5,8,9,10,11])if(!(fMas[i]>>b&1))L.push(b);if(!L.length)return;const b=choix(L);fMas[i]|=1<<b;G_MORCEAUX.ant(i,b,o)}
  mourir(i,o){
    const e=fEsp[i],E=ESP[e],s=fEch[i],x=fX[i],y=fY[i],z=fZ[i],c=cel4(x,z),g=o.genre;this.tues++;this.viv--;peur[c]=min(3,peur[c]+(E.masse>8?.5:.12));const co=COHORTES[fCoh[i]];if(co)co.perdues=(co.perdues||0)+1;
    this.surMort?.(i,E,o);if(fPor[i]){fPor[i]=0;G_P?.porteuseAbattue?.(x,y,z,o)}const dx=o.dx||0,dy=o.dy||0,dz=o.dz||0,h=E.h*s,cx=x+fNX[i]*h,cy=y+fNY[i]*h,cz=z+fNZ[i]*h;
    G_FX.sucs(cx,cy,cz,dx,dy,dz,g==='souffle'?1.6:g==='feu'?.3:1,s*E.ra);G_TERRAIN.marques.poser(x+dx*hasard(0,2.4),z+dz*hasard(0,2.4),hasard(1.2,2.5)*s*E.ra,g==='feu'?.5:0,g==='feu'?.35:hasard(.65,1),0,0,0,dx||dz?hasard(1.1,1.9):1,dx||dz?atan2(dz,dx)+PI/2:random()*TAU);
    // Reduite en morceaux, ou corps entier qui part
    const nb=g==='souffle'?floor(hasard(3,9)):g==='rail'?floor(hasard(2,6)):g==='plomb'?floor(hasard(1,5)):g==='balle'?floor(hasard(0,2.6)):g==='arc'?floor(hasard(0,2)):0;for(let k=0;k<nb;k++)this.arracher(i,o,E.masse>8?.6:1);
    if((g==='souffle'&&random()<.5||g==='plomb'&&random()<.4||g==='rail'&&random()<.7)&&E.masse<8){if(random()<.8){fMas[i]|=128;G_MORCEAUX.ant(i,7,o)}if(random()<.6){fMas[i]|=64;G_MORCEAUX.ant(i,6,o)}}
    G_SON?.a(g==='souffle'||g==='plomb'?'eclate':'craque',cx,cy,cz,E.masse>8?1.4:.9);
    fEt[i]=3;fT[i]=0;fMode[i]=0;const f=min(24,(o.pousse||5)/sqrt(E.masse));fVX[i]=fVX[i]*.55+dx*f*hasard(.6,1.15);fVZ[i]=fVZ[i]*.55+dz*f*hasard(.6,1.15);fVY[i]=(o.haut??f*.35)*hasard(.6,1.2)/sqrt(max(1,E.masse*.25))+hasard(.5,2.5);if(g==='feu')fBru[i]=max(fBru[i],.8);if(o.brule)fBru[i]=max(fBru[i],hasard(.5,1));
    // Rotation du corps qui bascule : axe horizontal perpendiculaire au coup
    this.orienter(i,fQ,i*4);const w=hypot(dx,dz);fNX[i]=w>.1?dz/w:autour0(1);fNZ[i]=w>.1?-dx/w:autour0(1);fNY[i]=autour0(.5);fSon[i]=hasard(2.5,5)+f*.28;
  }
  zone(x,y,z,R,d,o={}){
    let k=0;const S=R*1.75;if(o.geants!==false)for(const g of GEANTS)if(g.vif)k+=g.zone(x,y,z,R,d,o);const L=[];this.autour(x,z,S+3,(i,r2)=>L.push(i,r2));for(const i of this.air)if(fEt[i]===2){const r2=(fX[i]-x)**2+(fZ[i]-z)**2;if(r2<R*R&&abs(fY[i]-y)<R)L.push(i,r2)}
    for(let q=0;q<L.length;q+=2){const i=L[q],E=ESP[fEsp[i]],s=fEch[i],dy=fY[i]+E.h*s-y,l=sqrt(L[q+1])||.1,r=max(0,sqrt(L[q+1]+dy*dy*.7)-(E.ra+E.lg*.35)*s*.8),ux=(fX[i]-x)/l,uz=(fZ[i]-z)/l;
      if(r<R){const f=1-.6*(r/R)**2;k+=this.blesser(i,d*f,{genre:'souffle',...o,dx:ux,dz:uz,pousse:(o.pousse??26)*f,haut:(o.haut??(7+R*.55))*f,brule:o.brule??(r<R*.6)})}
      else if(r<S&&!o.sansSouffle&&E.masse<8){const f=1-(r-R)/(S-R);fVX[i]+=ux*(8+R*.35)*f;fVZ[i]+=uz*(8+R*.35)*f;fSon[i]=max(fSon[i],.2+.6*f)}}
    return k;
  }
  // Repere du corps : dos selon la normale, tete selon le cap
  orienter(i,t,o){
    const sc=sin(fCap[i]),cc=cos(fCap[i]),nx=fNX[i],ny=fNY[i],nz=fNZ[i],p=sc*nx+cc*nz;let fx=sc-nx*p,fy=-ny*p,fz=cc-nz*p;let l=hypot(fx,fy,fz);if(l<.05){fx=0;fy=1;fz=0;l=1}fx/=l;fy/=l;fz/=l;const lx=ny*fz-nz*fy,ly=nz*fx-nx*fz,lz=nx*fy-ny*fx,m=lx+ny+fz;let a,b,c,d;
    if(m>0){const s=.5/sqrt(m+1);d=.25/s;a=(ny*0+nz-fy)*s;b=(fx-lz)*s;c=(ly-nx)*s}else if(lx>ny&&lx>fz){const s=2*sqrt(max(1e-6,1+lx-ny-fz));d=(nz-fy)/s;a=.25*s;b=(nx+ly)/s;c=(fx+lz)/s}else if(ny>fz){const s=2*sqrt(max(1e-6,1+ny-lx-fz));d=(fx-lz)/s;a=(nx+ly)/s;b=.25*s;c=(fy+nz)/s}else{const s=2*sqrt(max(1e-6,1+fz-lx-ny));d=(ly-nx)/s;a=(fx+lz)/s;b=(fy+nz)/s;c=.25*s}
    t[o]=a;t[o+1]=b;t[o+2]=c;t[o+3]=d;
  }
  // ---------- Affichage : cinq niveaux de detail, et des ombres pour celles qui sont derriere aussi
  dessiner(cam){
    this.fr.setFromProjectionMatrix(this.mp.multiplyMatrices(cam.projectionMatrix,cam.matrixWorldInverse));for(const L of [...this.lots,...this.lo])if(L)for(const l of L)l.debut();
    const cx=cam.position.x,cy=cam.position.y,cz=cam.position.z,b=this.bo,zo=tan(cam.fov*PI/360)/.65,q=[0,0,0,1];
    for(let i=0;i<this.n;i++){const et=fEt[i];if(!et||et===6)continue;const e=fEsp[i],L=this.lots[e];if(!L)continue;const E=ESP[e],s=fEch[i],x=fX[i],y=fY[i],z=fZ[i],d=hypot(x-cx,y-cy,z-cz);b.center.set(x,y+E.h*s,z);b.radius=E.lg*1.7*s;const vu=this.fr.intersectsSphere(b),om=d<128;if(!vu&&!(om&&d<45))continue;
      if(et===3){q[0]=fQ[i*4];q[1]=fQ[i*4+1];q[2]=fQ[i*4+2];q[3]=fQ[i*4+3]}else this.orienter(i,q,0);
      const re=et===3?min(1,fT[i]*2.6):0,fr=et===3?max(0,1-fT[i]*1.6):et===2?.8:fMode[i]===1?.35:0,ap=et!==1||fY[i]>lireG(H,x,z)+.28?1:0,bl=et===3?.55+.40*fSem[i]:lim(1-fPV[i]/fPM[i],0,.99),pose=t=>{const o=t.k*20,a=t.t;if(t.k>=t.places)return false;t.k++;a[o]=x;a[o+1]=y+(e===2?fCourb[i]*.9*s:0);a[o+2]=z;a[o+3]=s;a[o+4]=q[0];a[o+5]=q[1];a[o+6]=q[2];a[o+7]=q[3];a[o+8]=fPh[i];a[o+9]=fAm[i]*1.55;a[o+10]=ap;a[o+11]=fr;a[o+12]=fMand[i];a[o+13]=fCourb[i];a[o+14]=re;a[o+15]=fTet[i];a[o+16]=fMas[i];a[o+17]=floor(bl*15)+fSem[i]*.98;a[o+18]=fBru[i];a[o+19]=et===3?max(0,.6-fT[i]*.4):1;return true};
      if(vu){const g=d*zo/(E.lg*.53*s)*this.qF[e];let l=g<7?0:g<20?1:g<56?2:g<150?3:4;while(l<5&&!pose(L[l]))l++}
      if(om){if(d<48)pose(this.lo[e][0]);pose(this.lo[e][1])}}
    // Trop de monde tout pres : les seuils se resserrent pour que les plus proches gardent le plus beau modele
    for(let e=0;e<3;e++){const L=this.lots[e];if(!L)continue;const plein=L[0].k>=L[0].places||L[1].k>=L[1].places*.93||L[2].k>=L[2].places*.93;this.qF[e]=lim(this.qF[e]*(plein?1.05:.995),1/this.qual,4)}
    G_CADAVRES?.dessiner(cam,this.fr);G_MORCEAUX?.dessiner(cam,this.fr);for(const L of [...this.lots,...this.lo])if(L)for(const l of L)l.fin();
  }
}
const tan=Math.tan;let dtG=.016;
function tournerQ(i,x,y,z,a){const l=hypot(x,y,z)||1,s=sin(a/2)/l,X=x*s,Y=y*s,Z=z*s,W=cos(a/2),o=i*4,b=fQ[o],c=fQ[o+1],d=fQ[o+2],w=fQ[o+3];let p=W*b+X*w+Y*d-Z*c,q=W*c-X*d+Y*w+Z*b,r=W*d+X*c-Y*b+Z*w,u=W*w-X*b-Y*c-Z*d;const n=1/hypot(p,q,r,u);fQ[o]=p*n;fQ[o+1]=q*n;fQ[o+2]=r*n;fQ[o+3]=u*n}
let G_ESSAIM=null,G_CADAVRES=null,G_MORCEAUX=null,G_FX=null,G_SON=null,G_FORT=null;const GEANTS=[];

// ===== 62-cerveau.js
// Le cerveau de l'Essaim : il deroule une bataille, manoeuvre par manoeuvre. Rien ne s'arrete entre deux assauts.
const ROUTE=[[20,-236],[26,-210],[20,-190],[8,-150],[14,-110],[5,-70],[0,-40]];
class Cerveau{
  // Une fente s'ouvre : la poussiere monte, puis elles sortent de la terre en grouillant. o : direction de la fente
  fente(x,z,n,d=3,m=O1,op={}){const o=op.o??random()*PI,L=min(9,2.5+n*.22);this.fentes.push({x,z,o,L,n:this.reel(n),d,m,vue:op.vue??34,t:0,e:0,a:0,f:0,c:null,k2:0})}
  fendre(dt){for(let i=this.fentes.length-1;i>=0;i--){const s=this.fentes[i];s.t+=dt;s.e-=dt;const y=sol(s.x,s.z),q=()=>{const u=(random()-.5)*s.L;return [s.x+cos(s.o)*u+autour0(.5),s.z+sin(s.o)*u+autour0(.5)]};
      if(!s.f){s.f=1;G_SON?.a('creuse',s.x,y,s.z,1.1,1.25);for(let k=0;k<s.L*1.6;k++){const [x,z]=q();G_TERRAIN.marques.poser(x,z,hasard(.7,1.3),.7,0,0,0,0)}}
      if(s.e<0){s.e=.09;const [x,z]=q();G_FX.poussiere(x,y,z,1.5+min(1,s.t)*1.4,4,1.2);for(let k=0;k<3;k++)G_FX.p(DEBRIS,x,y+.2,z,autour0(2),hasard(2,6),autour0(2),.8,hasard(.05,.16),.04,.20,.15,.11,1,.1,20,0,1)}
      if(s.t<.7)continue;if(!s.c)s.c=this.coh({mode:'champ',champ:1,vit:1.06,vue:s.vue});s.a+=dt*s.n/max(.3,s.d);while(s.a>=1&&s.n>s.k2){s.a--;s.k2++;const u=random(),e=u<s.m[0]?0:u<s.m[0]+s.m[1]?1:2,[x,z]=q(),j=G_ESSAIM.naitre(e,x,z,s.c,{cap:atan2(-x,-z)+autour0(.6),y:y-1.1});this.nes++;if(j>=0){fEt[j]=2;fVY[j]=hasard(7,10);fVX[j]=autour0(2);fVZ[j]=autour0(2);fSon[j]=.1}if(random()<.5)G_SON?.a('jaillit',x,y,z,.35,1.3)}if(s.k2>=s.n)this.fentes.splice(i,1)}}
  constructor(){this.vider()}
  vider(){this.colN=0;this.fentes=[];this.nids=[];this.sites=[];this.pon=null;this.prets=null;this.tH=0;this.tF=0;this.porteuses=[];this.assautN=1;this.tb=0;this.mult=1;this.file=[];this.sc=[];this.t=0;this.sapes=[];this.signes=[];this.fini=true;this.total=0;this.nes=0;this.dernier=0;COHORTES.length=0;COHORTES[0]={mode:'champ',champ:1,vue:30}}
  coh(o){for(let i=1;i<COHORTES.length;i++)if(COHORTES[i].libre&&COHORTES[i].n<=0){COHORTES[i]={vue:30,n:0,av:1e9,cx:0,cz:0,...o};return i}COHORTES.push({vue:30,n:0,av:1e9,cx:0,cz:0,...o});return COHORTES.length-1}
  // Ajoute n naissances reparties sur d secondes. m : melange [ouvrieres, soldates, acideuses]
  naitre(n,d,m,f){n=this.reel(n);this.total+=n;this.file.push({n,r:n,deb:n/max(d,.01),m,f,a:0})}
  // k : numero de bataille, ou une liste de scenes pour une prolongation
  lancer(V,o={}){this.colN=0;this.t=0;this.tH=0;this.V=V;this.fini=false;this.finir=0;this.assautN=1;G_ESSAIM.force=o.force??1;const D=DIF[o.dif??1];this.mult=D.m*(o.mult||1);this.ac=o.dif===0?.62:1;G_ESSAIM.maxJetons=V.jetons+(o.plus||0);G_ESSAIM.cadAtt=V.cad*(1-.12*(o.plus||0));G_ESSAIM.degats=V.deg*D.d*(1+.1*(o.plus||0));const pret=this.prets===V;if(!pret)for(const c of COHORTES)if(c)c.libre=true;COHORTES[0]??={mode:'champ',champ:1,vue:30};COHORTES[0].libre=false;this.sc=V.sc.map(e=>[...e]).filter(e=>!pret||e[0]>0||e[1]!=='site'&&e[1]!=='dormeur').sort((a,b)=>a[0]-b[0]);this.sortie=V.ty==='sortie'&&!o.plus;if(!pret){this.nids=[];this.sites=[]}this.eclot=0;this.aN=0;this.total=0;this.nes=pret?G_ESSAIM.viv:0;this.repli=V.repli||40;this.effectif=this.planifier(V.sc);for(const s of V.sc)if(s[1]==='fente'||s[1]==='terrier')this.total+=this.reel(s[4]);else if(s[1]==='colonne')this.total+=this.reel(s[2]);else if(s[1]==='site'&&s[0]<=0)this.total+=this.reel(s[4].n);this.nA=1+V.sc.filter(e=>e[1]==='assaut').length;
    // Les armees sont toutes en marche des le premier instant : on les voit descendre longtemps avant qu'elles arrivent
    const deja=['maree','phalange','tenaille','acides'];for(const [t,f,...a] of this.sc)if(deja.includes(f)){this.at=t;this[f](...a)}this.sc=this.sc.filter(e=>!deja.includes(e[1]));this.at=null;
    while(this.sc.length&&this.sc[0][0]<=0){const [,f,...a]=this.sc.shift();this[f](...a)}}
  // Instant d'arrivee sur la plaine d'une armee annoncee a l'instant t. a : part du chemin qu'elle aurait deja faite, a vive allure
  arrive(v,a=.5){const T=this.at??this.t,q=(1-a)*VOIES[v].l/22;return T-this.t+(T<=0?4+q*.5:q)}
  // L'armee de reserve attend sur les pentes, immobile, visible toute la bataille. C'est elle qui charge quand on tient encore
  reserve(){}
  // ---------- Les nids. Poses des le camp : on les voit avant de partir. Les betes dorment autour jusqu'au premier coup, ou jusqu'a ce qu'on s'approche
  preparer(V){this.V=V;this.prets=V;for(const [t,f,...a] of V.sc)if(t<=0&&(f==='site'||f==='dormeur'))this[f](...a)}
  plat(x0,z0,R=26){let b=-9,m=[x0,z0];for(let q=0;q<60;q++){const a=q*2.4,r=R*sqrt(q/60),x=x0+cos(a)*r,z=z0+sin(a)*r;let n=1;for(const [u,v] of [[0,0],[5,0],[-5,0],[0,5],[0,-5]])n=min(n,normaleDe(H,x+u,z+v,T1,2).y);const s=n-r*.0016-(HS[icm(x,z)]-H[icm(x,z)]>.5?.4:0);if(s>b){b=s;m=[x,z]}}return m}
  site(cap,d,o){const [x0,z0]=capVers(cap,d),m=o.m||O1,S={x:x0,z:z0,x0,z0,co:[],nids:[],eveil:0,t:0,et:'broute',te:hasard(1.5,5),tx:x0,tz:z0,cote:random()<.5?1:-1},k=o.pontes||0;this.sites.push(S);
    for(let i=0;i<k;i++){const a=(i-(k-1)/2),[x,z]=this.plat(x0+cos(cap*PI/180)*a*25,z0+sin(cap*PI/180)*a*25+(i&1?5:-5),10);this.pondre(x,z,o.eclot||100,S)}
    // Trois a six groupes, chacun son coin : ils ne se reveillent pas tous a la meme seconde
    const n=this.reel(o.n),g=o.g||lim(round(n/26),1,7);let f=0;for(let q=0;q<g;q++){const a=q/g*TAU+.4,r=g<2?0:k?16+4*k:17,[px,pz]=[x0+cos(a)*r,z0+sin(a)*r],u=round(n*(q+1)/g)-f,c=this.coh({mode:'attente',px,pz,dx:px-x0,dz:pz-z0,ray:3+sqrt(u)*1.5,champ:0,vit:1.05,vue:26});S.co.push(c);f+=u;for(let j=0;j<u;j++){const w=random(),e=w<m[0]?0:w<m[0]+m[1]?1:2,b=random()*TAU,l=sqrt(random())*(5+sqrt(u)*1.35);let ox=cos(b)*l,oz=sin(b)*l;/* Jamais au sommet d un rocher, de l arche ou d une paroi : elle nait plus pres du centre de la troupe */for(let t=0;t<9&&(praticable(px+ox,pz+oz)>sol(px+ox,pz+oz)+1.5||abs(sol(px+ox,pz+oz)-sol(x0,z0))>7);t++){ox+=(x0-px-ox)*.22;oz+=(z0-pz-oz)*.22}const i=G_ESSAIM.naitre(e,px+ox,pz+oz,c,{cap:random()*TAU,ox,oz});if(i>=0)fRep[i]=hasard(.5,3)}}if(o.eveil){this.total+=n;this.nes+=n;this.reveiller(S,1)}if(o.fourmilion)S.four=1;S.n=n}
  // Une ponte : des oeufs a casser avant l'eclosion. Chaque oeuf reste debout donne une portee
  pondre(x,z,tE,S){const N=PONTES.find(q=>!q.vif&&(!this.nids.includes(q)||q.mort&&!(q.enc>0)));if(N)this.nids=this.nids.filter(q=>q!==N);if(!N?.poser(x,z,random()*TAU,G_ESSAIM.force))return null;const m=this.V.sc.find(s=>s[1]==='site')?.[4]?.m||O1,k=this.reel(6),V0=this.V;Object.assign(N,{t:0,tE,S,ec0:0,av:0,enc:0});N.eclore=(X,Y,Z)=>{if(this.V!==V0||G_P.phase==='camp'||G_P.etat!=='jeu')return;const co=N.coE??=this.coh({mode:'champ',champ:0,vue:400,vit:1.12});if(!N.ec0){N.ec0=1;this.eclot++;G_HUD?.radio('eclosion');G_SON?.a(SONS.oeuf_eclot?'oeuf_eclot':'eclate',X,Y,Z,1.6)}this.total+=k;this.nes+=k;this.aN+=k;N.enc+=k;for(let q=0;q<k;q++)apres(q*.09+random()*.5+.01,()=>{if(this.V!==V0)return;this.aN--;N.enc--;if(G_P.phase!=='vague'){this.total--;return}const a=random()*TAU,j=G_ESSAIM.naitre(random()<m[1]?1:0,X+cos(a)*.6,Z+sin(a)*.6,co,{cap:a,y:Y});if(j>=0){fEt[j]=2;fVY[j]=hasard(3,7);fVX[j]=cos(a)*hasard(2,6);fVZ[j]=sin(a)*hasard(2,6);fSon[j]=.2}})};N.coE=undefined;S?.nids.push(N);this.nids.push(N);return N}
  // Elle traverse, s'arrete, pond, repart
  pondeuse(P,n,o){G_PONDEUSE?.naitre(P,n,o);this.pon=G_PONDEUSE}
  // Un colosse assis au bout de sa piste : il ne se leve que si on l'embete. dur : combien de fois plus resistant
  dormeur(v,dur=1){const av=G_COLOSSES.L.filter(c=>c.vif);G_COLOSSES.naitre(v,.995,{lat:0});for(const c of G_COLOSSES.L)if(c.vif&&!av.includes(c)){c.fige=2;c.pv*=dur;if(c.pvm)c.pvm*=dur;if(c.pvM)c.pvM*=dur;c.pvD=c.pv}}
  // Une file qui traverse : elle passe a l'ouest, du sud au nord. Un troncon attaque se retourne d'un bloc
  colonne(n,d,m){n=this.reel(n);const P=[[-196,150,1,9],[-128,92,1,9],[-104,30,1,9],[-112,-36,1,9],[-150,-96,1,9],[-168,-170,1,9]],g=ceil(n/24),A=G_ESSAIM;for(let q=0;q<g;q++){const c=this.coh({mode:'piste',piste:P,vit:.62,vue:13,champ:0,suite:0,maj(o,dt){if((o.perdues||0)>1&&o.mode==='piste'){o.mode='champ';o.champ=0;o.vue=300;o.vit=1.1}}});COHORTES[c].perdues=0;const u=round(n*(q+1)/g)-round(n*q/g);apres(q*d/g+.01,()=>{if(this.V!==V0||G_P.phase!=='vague')return;for(let j=0;j<u;j++){const w=random(),e=w<m[0]?0:w<m[0]+m[1]?1:2;A.naitre(e,-226+autour0(3)-j*.5,196+autour0(3)+j*.35,c,{cap:2.4,ox:autour0(2.2),oz:autour0(2.2)});this.nes++}this.colN--})}const V0=this.V;this.colN=g;COHORTES[0].champ=0;COHORTES[0].vue=400}
  // Avant qu'on les derange, elles vivent. Une petite troupe d'eclaireuses s'approche du bruit, s'arrete, regarde, hesite, repart. Une grosse troupe broute sur place.
  // Au camp, elles gardent leurs distances avec le joueur ; la foreuse en marche les rend plus hardies
  flaner(dt){const J=G_J.p,camp=G_P.phase==='camp';/* Une seule troupe a la fois vient voir de pres : les autres regardent de plus loin, et attendent leur tour */const calmes=this.sites.filter(S=>!S.eveil);let hardie=calmes.find(S=>S.hardie);if(!hardie&&calmes.length&&!this.sites.some(S=>S.eveil&&G_ESSAIM.viv-calmes.reduce((n,S)=>n+S.n,0)>0)){hardie=calmes.reduce((m,S)=>hypot(S.x,S.z)<hypot(m.x,m.z)?S:m);hardie.hardie=1}for(const S of this.sites){if(S.eveil||!S.co.length)continue;const pe=S.n<=14&&!S.nids.length,dj=hypot(J.x-S.x,J.z-S.z);S.te-=dt;let al=pe?2.6:1.1;
      if(camp&&pe&&dj<34&&S.et!=='recule'){S.et='recule';S.te=hasard(5,8);const l=dj||1,k=26/l;S.tx=S.x-(J.x-S.x)*k;S.tz=S.z-(J.z-S.z)*k}
      const r=hypot(S.x,S.z)||1,a=atan2(S.x,S.z);
      if(S.te<=0){if(S.et==='guette'){/* Vu. Elle s'ecarte, puis reviendra voir */S.et='broute';S.te=hasard(7,13);if(camp&&this.sites.length>1)S.hardie=0;const b=a+S.cote*hasard(.16,.34),R=min(hypot(S.x0,S.z0)+8,r+hasard(6,16));if(random()<.35)S.cote*=-1;S.tx=sin(b)*R;S.tz=cos(b)*R}
        else if(pe){S.et='approche';S.te=hasard(12,20);const b=a+S.cote*hasard(-.08,.14),R=!S.hardie?hasard(56,70):camp?hasard(38,44):this.t<12?hasard(36,40):hasard(23,29);S.tx=sin(b)*R;S.tz=cos(b)*R}else{S.et='broute';S.te=hasard(6,12);/* Une grosse troupe reste la : chacune bouge pour elle */}}
      if(S.et==='recule')al=6.4;const dx=S.tx-S.x,dz=S.tz-S.z,d=hypot(dx,dz);if(S.et!=='guette'){if(d>.6){const v=min(al,.6+d*.5)*dt/d,X=S.x+dx*v,Z=S.z+dz*v;/* Jamais dans la paroi : elle se ravise */if(normaleDe(H,X,Z,T1,2).y>.72&&hypot(X,Z)<200){S.x=X;S.z=Z}else{S.tx=S.x;S.tz=S.z;S.te=min(S.te,1)}}else if(S.et==='approche'){S.et='guette';S.te=hasard(3.5,7)}else if(S.et==='recule')S.et='broute'}
      for(const c of S.co){const o=COHORTES[c];if(!o||o.mode!=='attente')continue;o.px=S.x+o.dx;o.pz=S.z+o.dz;o.al=al;o.guet=S.et==='guette'}}}
  reveiller(S,vite){if(S.eveil)return;S.eveil=1;G_SON?.a('stridulation',S.x,sol(S.x,S.z)+3,S.z,2.2,.9,2);S.co.forEach((c,i)=>apres(i?hasard(1.2,3.4)*i*(vite?.5:1):.01,()=>{const o=COHORTES[c];if(o&&o.mode==='attente'){o.mode='champ';o.champ=0;o.vue=400}}));if(S.four)apres(6,()=>{if(G_P.etat==='jeu'&&G_P.phase==='vague')this.fourmilion(S.x+autour0(6),S.z+autour0(6))})}
  suivreNids(dt){const J=G_J.p;for(const S of this.sites)if(!S.eveil){let k=0;for(const c of S.co){const o=COHORTES[c];if(o?.perdues>0||o?.touche)k=1}for(const N of S.nids)if(N.touche)k=1;if(k||hypot(J.x-S.x,J.z-S.z)<34+S.nids.length*9)this.reveiller(S,k)}
    for(const c of G_COLOSSES.L)if(c.vif&&c.fige===2&&(c.moi+c.eux>0||hypot(c.p.x-J.x,c.p.z-J.z)<(this.V.laisser?26:110)||!this.V.laisser&&this.sites.length&&this.sites.every(S=>S.eveil&&S.nids.every(N=>N.mort)))){c.fige=0;G_SON?.j('colosse_cri',.7);if(this.V.laisser)G_HUD?.radio('dormeur_reveil')}
    let deb=0;for(const N of this.nids){if(N.mort)continue;if(!N.vif||N.reste<=0){N.mort=1;N.vif=false;G_P?.ponteTombe?.(N);continue}deb++;if(!N.av&&N.t>N.tE-20){N.av=1;G_HUD?.alerte('oeufs_restent')}}this.oeufs=deb}
  // La percee : sous terre, mais du meme cote que l'armee, entre elle et nous
  percee(n,d=4){const F=this.V.fr||['N'],v=VOIES[choix(F)].cap+autour0(12),J=G_J.p,av=J.x*sin(v*PI/180)-J.z*cos(v*PI/180),[x,z]=capVers(v,max(hasard(38,52),min(150,av+hasard(20,28))));this.sape(x,z,n,d,[1,0,0]);G_HUD?.venue?.(x,z)}
  // Une bouche s'ouvre au loin, a tel cap et telle distance : la terre fume, puis elles sortent
  terrier(cap,d,n,t,m=O1){const [x0,z0]=capVers(cap+autour0(5),d+autour0(6));let x=x0,z=z0;for(let q=0;q<9&&(normaleDe(H,x,z,T1,2).y<.86||sol(x,z)>Y0+9);q++){const a=random()*TAU,r=8+q*4;x=x0+cos(a)*r;z=z0+sin(a)*r}G_DECOR?.terrier(x,z,atan2(-x,-z));this.fente(x+sin(atan2(-x,-z))*2.6,z+cos(atan2(-x,-z))*2.6,n,t,m,{vue:22,o:atan2(-z,x)});G_SON?.a(SONS.terrier?'terrier':'creuse',mix(x,G_J.p.x,.55),sol(x,z)+2,mix(z,G_J.p.z,.55),1.5);G_HUD?.venue?.(x,z);for(let k=0;k<26;k++)G_FX.p(FUMEE,x+autour0(3),sol(x,z)+hasard(0,3),z+autour0(3),autour0(3),hasard(4,13),autour0(3),hasard(3,6.5),1.2,hasard(5,9),.54,.41,.27,.42,.8,.6,0,0,random()*.8)}
  // Celui qui regarde, sur la crete. Il ne bouge pas, il ne compte pas
  guetteur(v,a){G_COLOSSES.naitre(v,a,{lat:-18});for(const c of G_COLOSSES.L)if(c.vif)c.fige=1}
  intro(){if(G_P.deja)return;G_NAVETTE.venir('part',34,47);apres(.6,()=>G_HUD?.radio('navette'))}
  // Effectif reellement prevu, pour que la jauge dise vrai
  reel(n){return max(1,round(n>=6?n*this.mult:n))}
  planifier(sc){const q=n=>this.reel(n);return sc.reduce((s,[,f,a,b,c])=>s+(f==='maree'?q(b):f==='phalange'?b+q(c):f==='tenaille'?2*q(a/2):f==='acides'?q(this.ac<1?ceil(b*this.ac):b):f==='rapt'?q(a):f==='sape'||f==='fente'||f==='terrier'?q(c):f==='percee'||f==='colonne'?q(a):f==='site'?q(c.n):0),0)}
  maj(dt){this.flaner(dt);
    // Au camp, c'est la foreuse qui lance la mission. On peut aussi la provoquer : un coup de feu, ou marcher droit sur une grosse troupe, apres un avertissement
    if(G_P.phase==='camp'){const J=G_J.p;let pr=1e9;for(const S of this.sites){const d=hypot(J.x-S.x,J.z-S.z)-(S.n>14?9:0)-S.nids.length*6;if(d<pr)pr=d}this.dMin=pr;if(pr<13)G_P.lancerIci('Elles t’ont repéré');for(const c of G_COLOSSES.L)if(c.vif&&c.fige===2&&c.moi>0)G_P.lancerIci('Il t’a senti');return}
    if(!this.fini){this.t+=dt;while(this.sc.length&&this.sc[0][0]<=this.t){const [,f,...a]=this.sc.shift();this[f](...a)}}
    for(let q=this.file.length-1;q>=0;q--){const F=this.file[q];F.a+=dt*F.deb;while(F.a>=1&&F.r>0){if(G_ESSAIM.viv>CAPVIV){F.a=1;break}F.a--;F.r--;this.nes++;const u=random(),e=u<F.m[0]?0:u<F.m[0]+F.m[1]?1:2;F.f(e,F)}if(F.r<=0)this.file.splice(q,1)}
    for(const c of COHORTES)if(c&&!c.libre&&c.maj)c.maj(c,dt);this.suivrePorteuses(dt);this.signaler(dt);this.saper(dt);this.fendre(dt);this.suivreNids(dt);
    if(!this.fini&&!this.sc.length&&!this.file.length&&!this.sapes.length&&!this.fentes.length&&!(this.colN>0)&&!(this.aN>0)&&!this.nids.some(N=>!N.mort)&&!this.pon?.la&&(this.V.laisser||!G_COLOSSES.L.some(c=>c.vif&&c.fige===2))){const F=GEANTS[0],g=GEANTS.some((x,i)=>i&&x.vif&&!x.fige),v=G_ESSAIM.viv+G_MAREE.viv-G_MAREE.res;if(!g&&!F.vif&&!G_J.saisi&&(v<=0||G_ESSAIM.proche>42||this.tH>25)&&v<=min(12,max(this.total<60?0:2,this.total*.01)))this.fini=true;else if(!g&&(v<this.total*.10||!this.sortie&&this.t>this.V.sc[this.V.sc.length-1][0]+75)){this.tH+=dt;this.hallali(dt);
        // Le fourmilion ne retient pas la mission : seul en piste, il finit par s'enfoncer
        if(F.vif&&(this.tF+=dt)>32&&F.et==='nage'){F.vif=false;F.et='';this.tF=0;G_HUD?.dire('Le fourmilion s’enfonce',2)}}if(!g)this.debloquer(dt);
      // Les derniers colosses ne restent pas au loin : ils avancent
      if(v<this.total*.05)for(const c of G_COLOSSES.L)if(c.vif&&!c.rage&&!c.fige){c.rage=1;c.arret=min(c.arret,78)}}
  }
  // Les dernieres foncent sur le joueur : pas de chasse au trainard
  hallali(dt){
    // Passe 45 s, celles qui restent a l'ecart se replient sous terre : une vague finit toujours
    if(this.tH>this.repli&&random()<dt*(this.repli<20?9:4)){const E=G_ESSAIM,i0=floor(random()*E.n);for(let k=0;k<E.n;k++){const i=(i0+k)%E.n;if(fEt[i]===1&&hypot(fX[i]-G_J.p.x,fZ[i]-G_J.p.z)>14){G_FX.poussiere(fX[i],fY[i],fZ[i],2.2,7);fEt[i]=0;E.libres.push(i);this.total--;break}}}
    this.th=(this.th||0)-dt;if(this.th>0)return;this.th=G_ESSAIM.viv<26?.5:4;let m=null;for(const c of COHORTES)if(c&&c.mode!=='piste'&&c.k&&c.champ!==0&&(!m||c.av<m.av))m=c;if(m){m.mode='champ';m.champ=0;m.vue=400;m.vit=1.08;m.maj=null}}
  // Une survivante coincee huit secondes loin du joueur est remise en chasse, puis abandonnee
  debloquer(dt){this.tb-=dt;if(this.tb>0)return;this.tb=1;const E=G_ESSAIM,presse=this.tH>25;for(let i=0;i<E.n;i++){if(fEt[i]!==1||COHORTES[fCoh[i]]?.mode==='attente'||!presse&&(fMode[i]===2||fMode[i]===3||fEsp[i]===2&&fRep[i]>-4)){fGt[i]=0;continue}if(hypot(fX[i]-fGx[i],fZ[i]-fGz[i])>1.6||hypot(fX[i]-G_J.p.x,fZ[i]-G_J.p.z)<9&&abs(fY[i]-G_J.p.y)<4){fGx[i]=fX[i];fGz[i]=fZ[i];fGt[i]=0;continue}if(++fGt[i]===8){fCoh[i]=0;fSeg[i]=0;const c=COHORTES[0];c.champ=0;c.vue=400;fX[i]+=autour0(3);fZ[i]+=autour0(3);fY[i]=praticable(fX[i],fZ[i])+.2}else if(fGt[i]>18){fEt[i]=0;E.libres.push(i);fGt[i]=0;this.total--}}}
  signe(ty,x,z,d,f=1){this.signes.push({ty,x,z,t:d,f})}
  signaler(dt){for(let i=this.signes.length-1;i>=0;i--){const s=this.signes[i];s.t-=dt;const d=hypot(s.x-G_J.p.x,s.z-G_J.p.z);
      if(s.ty==='cailloux'){if(random()<dt*30*s.f){const z=s.z+autour0(46),x=-64+autour0(5),y=sol(x-9,z);G_FX.p(DEBRIS,x,y-1,z,hasard(2,7),hasard(0,3),autour0(2),hasard(1.6,3),hasard(.1,.4),.1,.36,.33,.28,1,.05,20,0,1);if(random()<.4)G_FX.p(FUMEE,x,y-hasard(0,14),z,hasard(1,3),0,autour0(1),hasard(1.5,3),.6,3.4,.45,.41,.35,.35,1);if(random()<.12)G_SON?.a('gravats',x,y,z,.5)}}
      else if(s.ty==='pins'){if(random()<dt*3)G_FX.p(FUMEE,s.x+autour0(16),sol(s.x,s.z)+hasard(3,8),s.z+autour0(24),autour0(2),hasard(1,3),autour0(2),hasard(2,4),1,4,.20,.19,.12,.3,1);if(random()<dt*.9)G_SON?.a('arbre_tombe',s.x,sol(s.x,s.z),s.z,.6)}
      else if(s.ty==='tremble')G_SISMIQUE=max(G_SISMIQUE,min(1,s.t*.6)*s.f);if(s.t<=0)this.signes.splice(i,1)}}
  // ---------- Manoeuvres
  calme(){G_HUD?.alerte('silence',200);G_SON?.a('stridulation',10,Y0+40,-210,2.2,.9,2.4);apres(1.7,()=>G_SON?.a('stridulation',-30,Y0+40,-205,1.8,1.05,2.4));this.signe('tremble',0,-100,7,.35)}
  radio(t,d){G_HUD?.radio(t,d)}
  alerte(){G_SON?.j('sirene',.7)}
  cor(){G_SON?.j('cor',1);G_SISMIQUE=max(G_SISMIQUE,.35)}
  assaut(n){this.assautN=n;G_P?.assaut?.(n,this.nA)}
  // Une armee sur une voie : elle est vue de loin, puis entre sur la plaine
  maree(v,n,d,m=O1,o={}){n=this.reel(n);const c=o.coh??this.coh({mode:'champ',champ:o.champ??1,vit:o.v??1,vue:o.vue??30});const f=G_MAREE.lancer(v,n,d,m,{...o,arrive:o.arrive??this.arrive(v,o.avance),coh:c});this.total+=f;this.nes+=f;return c}
  colosses(v,n,a=.4){for(let i=0;i<n;i++)G_COLOSSES.naitre(v,a-i*.05,{lat:n>1?(i%2?1:-1)*(12+7*i)*.8:autour0(16)});if(G_CERVEAU.t>4)G_SON?.j('colosse_cri',.6)}
  charger(n){const f=G_MAREE.liberer(n);this.total+=f;this.nes+=f;this.effectif+=f;G_SON?.j('cor',1)}
  // En Recrue, moins de cracheuses : leur acide se lit et s'evite avant de faire nombre
  acides(v,n){if(this.ac<1)n=ceil(n*this.ac);return this.maree(v,n,5,[0,0,1],{avance:.5,larg:.8})}
  // Deux groupes par les flancs, prudents, qui cherchent le chemin le moins couvert
  tenaille(n,d,m=O1){this.maree('NE',n/2,d,m,{avance:.55,champ:2,v:1.12});this.maree('O',n/2,d,m,{avance:.55,champ:3,v:1.12})}
  // Un mur de soldates marche au meme pas ; la foule se tient derriere
  phalange(v,s,n,d){const c=this.coh({mode:'champ',champ:1,vit:1}),T0=this.arrive(v,.52),f=G_MAREE.lancer(v,s,1.2,[0,1,0],{arrive:T0,larg:.9,coh:c});this.total+=f;this.nes+=f;const k=this.coh({mode:'champ',champ:1,vit:.8}),g=G_MAREE.lancer(v,this.reel(n),d,O1,{arrive:T0+3.5,coh:k});this.total+=g;this.nes+=g}
  // Quelques-unes contournent, prudentes, et cherchent le dos du joueur
  rapt(n){const c=this.coh({mode:'champ',champ:3,vit:1.28,vue:34,t:0,maj(o,dt){o.t+=dt;if(o.av<52){o.champ=0;o.vue=90;o.maj=null}}});const L=[[-232,-24,PI/2],[-150,-228,0],[150,226,PI],[-60,236,PI]],[x,z,cap]=choix(L);this.naitre(n,.5,[1,0,0],e=>G_ESSAIM.naitre(e,x+autour0(6),z+autour0(6),c,{cap}))}
  // La terre se souleve, tremble, puis s'ouvre
  sape(x,z,n,d=4,m=[1,0,0]){if(x==='joueur'){const a=random()*TAU,r=hasard(7,11);x=lim(G_J.p.x+cos(a)*r,-60,60);z=lim(G_J.p.z+sin(a)*r,-60,60);if(abs(x)<8&&abs(z)<8){x=x<0?-11:11}}this.sapes.push({x,z,n,d,m,t:0,e:0});this.signe('tremble',x,z,3.6,.9);G_SON?.a('creuse',x,Y0,z,1.4)}
  saper(dt){for(let i=this.sapes.length-1;i>=0;i--){const s=this.sapes[i];s.t+=dt;s.e-=dt;const y=sol(s.x,s.z),u=s.t/3.2,d=hypot(s.x-G_J.p.x,s.z-G_J.p.z);G_SON?.boucle('tremblement',.9/(1+d*.03));if(s.e<0){s.e=.12;G_TERRAIN.bourrelet(s.x+autour0(1.6),s.z+autour0(1.6),2.2,.55*u);G_FX.poussiere(s.x+autour0(2),y,s.z+autour0(2),2+2*u,4+6*u,1+2*u);for(let k=0;k<3*u;k++)G_FX.p(DEBRIS,s.x+autour0(2),y+.4,s.z+autour0(2),autour0(2),hasard(2,6),autour0(2),.9,hasard(.06,.2),.05,.16,.13,.10,1,.1,20,0,1)}
      if(s.t>3.2){this.sapes.splice(i,1);const R=3;G_TERRAIN.modeler(s.x,s.z,R*1.7,(k,X,Z,h)=>{const q=hypot(X-s.x,Z-s.z)/R*(1+.2*gn(X,Z));if(q>1.7)return h;SOLD[k*4]=max(SOLD[k*4],255*(1-rampe(q,.8,1.6)));return q<1?min(h,H0[k]-1.7*(1-q*q)):max(h,H0[k]+.55*exp(-(((q-1.1)/.3)**2)))});G_FORT.zone(s.x,y,s.z,3.6,260);G_FORT.sale(s.x,s.z,6);G_SON?.a('jaillit',s.x,y,s.z,1.6);G_FX.sec=max(G_FX.sec,1.1/(1+d*.03));G_FX.poussiere(s.x,y,s.z,7,26,5);
        for(let k=0;k<46;k++){const a=random()*TAU,v=hasard(2,9);G_FX.p(k%2?DEBRIS:FUMEE,s.x+cos(a),y+.5,s.z+sin(a),cos(a)*v,hasard(8,20),sin(a)*v,hasard(1,2.4),k%2?hasard(.1,.4):.6,k%2?.1:3.4,.16,.13,.10,k%2?1:.8,k%2?.1:.8,k%2?22:14,0,k%2)}if(d<R+1.5&&!G_J.mort){G_J.v.y=11;G_J.sol=false;G_J.blesser(20,s.x,s.z,8)}
        const c=this.coh({mode:'champ',champ:0,vue:120,vit:1.1});this.naitre(s.n,s.d,s.m,e=>{const a=random()*TAU,j=G_ESSAIM.naitre(e,s.x+cos(a)*.8,s.z+sin(a)*.8,c,{cap:a});if(j>=0){fEt[j]=2;fVY[j]=hasard(9,15);fVX[j]=sin(a)*hasard(2,7);fVZ[j]=cos(a)*hasard(2,7);fY[j]=sol(s.x,s.z)-.6;fSon[j]=.15}if(random()<.4)G_FX.poussiere(s.x,sol(s.x,s.z)+.4,s.z,2.4,4,3)})}}}
  fourmilion(x,z){GEANTS[0].naitre(x??hasard(-24,24),z??-56)}
  reine(){GEANTS[1].naitre();this.radio('reine')}
  // La porteuse traverse la plaine avec une caisse d'armes sur le dos, puis repart par ou elle peut. Une seule occasion
  porteuse(){const s=random()<.5?1:-1,z0=hasard(-128,-88),P=[[s*150,z0-34,1,12],[s*70,z0+hasard(-6,14),1,12],[s*-10,z0+hasard(-12,10),1,12],[s*-90,z0-14,1,12],[s*-170,z0-60,1,12],[s*-238,z0-90,1,6]],c=this.coh({mode:'piste',piste:P,vit:1.18,vue:0,champ:1}),x=s*240,z=z0-70,i=G_ESSAIM.naitre(0,x,z,c,{cap:-s*PI/2});if(i<0)return;fPM[i]=fPV[i]=ESP[0].pv*G_ESSAIM.force*15;fEch[i]=1.42;fPor[i]=1;this.porteuses.push({i,g:fGen[i],t:0});G_SON?.a('porteuse',x,Y0+4,z,3);G_P?.annoncerPorteuse?.()}
  suivrePorteuses(dt){for(let k=this.porteuses.length-1;k>=0;k--){const o=this.porteuses[k],i=o.i;o.t+=dt;if(fGen[i]!==o.g||fEt[i]!==1&&fEt[i]!==2){this.porteuses.splice(k,1);continue}o.x=fX[i];o.y=fY[i];o.z=fZ[i];o.c=(o.c||0)-dt;if(o.c<0){o.c=2.6;G_SON?.a('porteuse',o.x,o.y+2,o.z,1.6)}if(fSeg[i]>=5&&(abs(o.x)>226||abs(o.z)>226)||o.t>60){fEt[i]=0;fPor[i]=0;G_ESSAIM.libres.push(i);this.porteuses.splice(k,1);G_P?.porteusePartie?.()}}}
}
let CAPVIV=4600,G_CERVEAU=null;

// ===== 63-gardes.js
// Les quinze missions. Deux sorties, puis un assaut, cinq fois. Le bruit de la foreuse attire de plus en plus de monde. Aucun nid : on en parle, on ne le voit pas.
// Sortie : c'est nous qui allons au-devant. Assaut : l'armee vient d'un seul front, vue de tres loin.
// site : cap en degres (0 nord, 90 est), distance au puits, {pontes, eclot : secondes avant l'eclosion, n : combien autour, g : groupes, m : melange [ouvrieres, soldates, acideuses]}
// maree : piste, combien, etale sur tant de secondes, melange, options (avance : regle l'instant d'arrivee). pv : resistance propre a la mission. ouie : a combien de kilometres on entend la foreuse
const VOIX={
  "accueil": "Ah. Le chasseur. T'es en retard. Le vaisseau du Comptoir vient de repartir, et y'en aura pas d'autre avant qu'on ait du minerai.",
  "m1_brief": "Y'a deux éclaireuses qui traînent, au nord. Deux. Démarre la foreuse, et va leur dire bonjour.",
  "m1_debut": "Voilà, elle tourne. Vas-y mollo avec le pistolet, mon grand. Faut insister un peu.",
  "m1_fin": "Pas mal. T'as du sang sur la visière. Enfin, du jus.",
  "m2_debut": "Elles ont laissé des traces. Trois petits groupes, pas plus. Elles viennent voir qui fait ce raffut.",
  "m3_brief": "Bon. Je t'explique. La foreuse, ça s'entend. Et la famille a entendu. Elles arrivent toutes par le nord. Prépare-toi.",
  "m3_debut": "Les voilà. Ah oui, quand même.",
  "m4_debut": "Une troupe, à l'ouest. Y'en a des grosses, avec un casque. Tire pas dans le casque.",
  "m5_debut": "Y'a un grand machin qui roupille au nord-ouest. Tu nettoies autour. Lui, tu le touches pas. T'as compris ? Tu le touches pas.",
  "m6_brief": "Le défilé, à l'est. Elles vont sortir de là-dedans serrées comme des clopes dans un paquet.",
  "m6_debut": "Laisse-les venir. Et là, tu fais le ménage.",
  "m7_debut": "Y'a une très, très grosse bête qui traverse la plaine. Et elle pond. Va me casser ces œufs avant que ça éclose.",
  "m8_debut": "Une colonne, en balade, à l'ouest. Elles vont quelque part. Fais en sorte que non.",
  "m9_brief": "Alors là, mon grand, j'ai arrêté de compter. Tout le nord descend. Le Comptoir demande si on livre toujours jeudi.",
  "m9_debut": "Respire. Moi, j'en allume une.",
  "m9_eau": "Oh. De l'eau. De l'eau !",
  "m9_fin": "Trente ans que je creuse des trous. Bon. C'est la fumée, ça pique les yeux.",
  "m10_debut": "Trois pontes devant le défilé, et des gardes autour. Elles protègent les petits. Ça se respecte. Casse tout.",
  "m11_debut": "Il pleut. Il pleut jamais, ici. Je crois que la planète nous fait la gueule.",
  "m12_brief": "La plaine, au sud. Toute la plaine. J'ai demandé au Comptoir de nous évacuer. Ils m'ont envoyé un formulaire.",
  "m12_debut": "Allez. On fait comme d'habitude. Toi tu tires, moi je râle.",
  "m13_debut": "Le grand cratère. Y'a un truc dedans qui avale les camions. On en avait deux, des camions.",
  "m14_debut": "C'est elle qui pond, depuis le début. Cette fois, tu la laisses pas repartir.",
  "m15_brief": "Bon. C'est la der. Elle monte, la vieille, avec toute sa famille. J'ai mis du café.",
  "m15_debut": "Si on s'en sort, j'arrête de fumer. Non. Faut pas exagérer.",
  "reine": "La voilà. Ah, elle est pas commode, celle-là non plus.",
  "reine_morte": "Elle est tombée. Écoute. On entend le vent.",
  "victoire": "Voilà. La planète est à nous. Enfin, le trou. Merci, mon grand.",
  "vague_2": "T'endors pas. Y'a du rab.",
  "vague_3": "Dernier service. Après, on ferme.",
  "tenue_1": "C'est bon, c'est calme. On remballe, ou t'en veux encore ?",
  "tenue_2": "Encore ? T'as rien d'autre à faire, toi.",
  "nettoye": "C'est propre. Rentre au camp.",
  "vaisseau": "Le Comptoir. Regarde-moi ça, pas une rayure. Ils nous prennent le fer au prix du sable.",
  "mordu_puits": "Hé ! Elles bouffent la foreuse !",
  "mordu_camp": "Elles sont dans le camp, là. Je dis ça, je dis rien.",
  "camp_bas": "On va tout perdre. Ramène-toi, maintenant !",
  "camp_perdu": "C'est fini. Laisse tomber. Cours.",
  "mort": "Chasseur ? Oh. Réponds, quoi.",
  "baudet_tombe": "Un robot par terre. Encore un.",
  "contrat": "Tiens. L'armurier a un truc pour toi. Reviens vivant, et c'est à toi.",
  "vie_basse": "T'es en miettes. Recule.",
  "saisi": "Elle te tient ! Bouge !",
  "carnage": "Dis donc. T'es pas là pour faire semblant.",
  "colosse_mort": "Plus il est grand, plus il fait de bruit en tombant.",
  "foudre": "Le Comptoir nous offre un tir du ciel. Dis-moi où.",
  "geant_1": "Tu vois le grand, là-bas ? Il passe tous les jours. Laisse-le passer.",
  "geant_2": "Y'a quelque chose qui nage dans le sable. J'ai pas demandé quoi.",
  "colere": "Le sol a bougé, cette nuit. Elle nous aime pas, cette planète. C'est réciproque.",
  "editeur": "Fais-toi plaisir. C'est ton bac à sable.",
  "m5_fin": "Il a même pas ouvert un œil. C'est bien. On respire.",
  "dormeur_reveil": "Je t'avais dit de pas le toucher ! Cours !",
  "oeufs_restent": "Les œufs, mon grand. Les œufs d'abord.",
  "eclosion": "Ça éclot ! Fallait faire plus vite.",
  "oeufs_finis": "Plus un œuf. Je mangerai plus jamais d'omelette.",
  "pondeuse_morte": "Elle est tombée. Y'a plus personne pour pondre. À part la vieille.",
  "nid_1": "Les anciens disent qu'il y a un nid, là-haut. Un vrai. Personne en parle. Fais comme eux.",
  "nid_2": "On nous entend à douze kilomètres, maintenant. Y'a quoi, à douze kilomètres ? Voilà. J'aime pas ça.",
  "nid_3": "Cette nuit, la montagne a respiré. J'ai pas rêvé. J'étais réveillée.",
  "geant_tir_1": "Baisse ton arme. Maintenant. Il t'a vu.",
  "geant_tir_2": "Mais qu'est-ce que t'as fait. Il vient. Cours !",
  "ecrase": "Je te l'avais dit. Je leur dis à tous.",
  "vaisseau_pose": "Le Comptoir est posé. Va leur vendre ça avant qu'ils changent d'avis.",
  "cal_1": "Un pistolet. Tu viens avec un pistolet. Attends, je ris. Voilà, c'est fait.",
  "cal_2": "Touche pas à celle du fond. Elle n'aime pas les inconnus.",
  "cal_3": "J'ai désamorcé des bombes pendant trente ans. Il me manque un doigt, et de l'humour.",
  "cal_4": "Celles-là sont propres, huilées, et mieux élevées que toi.",
  "cal_5": "Tu reviens entier. Statistiquement, c'est agaçant.",
  "cal_6": "Bon. On passe aux choses qui laissent des trous.",
  "cal_nid": "Le Nid ? Baisse la voix. J'ai des capteurs, et ils ont peur.",
  "cal_neuf": "Nouvelle arrivée. Dis-lui bonjour. Doucement.",
  "cal_armure": "Une pièce de plus sur ton armure. Cette fois, c'est vissé.",
  "cal_grenade": "Des grenades. Tu dégoupilles, tu lances, et tu comptes jusqu'à loin.",
  "cal_refus": "Avec quoi ? Tes poches font un bruit de vide.",
  "equ_1": "On m'a promis une cathédrale. J'ai eu un trou. Bonjour.",
  "equ_2": "Avant de bâtir, on regarde le terrain. Après, on pleure.",
  "equ_3": "Une butte, c'est simple. Et pourtant, tu vas la poser de travers.",
  "equ_4": "Elles grimpent aux murs. Pas aux tours. J'ai compris ça avant tout le monde.",
  "equ_5": "Tout ce que je construis finit mangé. Je ne le prends pas personnellement. Si.",
  "equ_6": "Onze mètres. On voit la plaine entière. C'est presque de l'architecture.",
  "equ_nid": "Le Nid n'a pas été bâti. Il a poussé. Ça m'empêche de dormir, et je ne dors pas.",
  "equ_pose": "Acceptable.",
  "equ_neuf": "J'ai de nouveaux plans. Essaie de ne pas les plier.",
  "equ_refus": "Il manque des matériaux. Et du goût.",
  "equ_tombe": "Elles ont mangé mon travail. Elles l'ont mangé.",
  "com_1": "Bienvenue au Comptoir. Votre minerai a été évalué. Sa valeur a baissé pendant l'évaluation.",
  "com_2": "Merci de votre confiance. Elle vous sera facturée.",
  "com_3": "Le Comptoir ne confirme pas l'existence du Nid. Le Comptoir ne s'en approche pas non plus.",
  "com_4": "Des carcasses. Comme c'est pittoresque. Nous les prenons.",
  "com_5": "Votre espérance de vie a été revue. Votre contrat aussi.",
  "com_6": "Nous apprécions votre sacrifice. Merci de signer en bas.",
  "com_vide": "Vous n'avez rien à vendre. Le Comptoir vous souhaite une excellente journée."
},O1=[1,0,0],BATAILLES=[
  // ---------- 1. La halte
  {ty:'sortie',brief:'m1_brief',nom:'Deux éclaireuses',txt:'Elles rôdent autour du camp, avancent, regardent, repartent. Deux, puis une autre. Prends ton temps, et vise.',ouie:1,pv:1.9,h:[1.2,1.5],jetons:1,cad:1.45,deg:.5,repli:8,sc:[[0,'site',6,58,{n:2,g:1}],[0,'site',28,92,{n:1,g:1}],[1,'radio','m1_debut']]},
  {ty:'sortie',nom:'Des traces',txt:'Trois petits groupes tournent à l’ouest. Une douzaine en tout. Ne te laisse pas entourer.',ouie:2,pv:1.5,h:[2.0,2.5],jetons:2,cad:1.3,deg:.5,repli:8,sc:[[0,'site',300,66,{n:3,g:1}],[0,'site',276,96,{n:4,g:1}],[0,'site',252,112,{n:5,g:1}],[1,'radio','m2_debut']]},
  {ty:'assaut',brief:'m3_brief',fr:['N'],nom:'La famille',txt:'Les éclaireuses ont parlé. Elles descendent par le nord, en trois fois.',ouie:3,pv:1.25,h:[2.6,3.4],jetons:2,cad:1.2,deg:.54,repli:10,sc:[
    [0,'maree','N',14,5,O1,{avance:.72}],[3,'radio','m3_debut'],[20,'maree','N',24,8,O1,{avance:.70}],[44,'assaut',2],[45,'cor'],[46,'maree','N',36,9,O1,{avance:.68}]]},
  // ---------- 2. Le campement
  {ty:'sortie',nom:'Une troupe',txt:'À l’ouest. Les soldates sont blindées de face : passe derrière.',ouie:4,pv:1.1,h:[9.7,10.4],jetons:3,cad:1.1,deg:.62,repli:10,sc:[[0,'site',274,112,{n:70,g:4,m:[.94,.06,0]}],[1,'radio','m4_debut']]},
  {ty:'sortie',nom:'Le dormeur',txt:'Un colosse dort au nord-ouest. Nettoie autour, et surtout, ne le touche pas.',ouie:5,h:[11.8,12.6],colosses:1,jetons:3,cad:1.05,deg:.64,repli:12,laisser:1,sc:[[0,'dormeur','NO',2.4],[0,'site',322,128,{n:90,g:5,m:[.97,.03,0]}],[1,'radio','m5_debut']]},
  {ty:'assaut',brief:'m6_brief',fr:['E'],nom:'Le défilé',txt:'La gorge fait douze mètres de large. Elles sont six cents à vouloir passer.',ouie:7,h:[12.3,13.1],jetons:3,cad:1,deg:.68,repli:12,sc:[
    [0,'maree','E',90,14,O1,{avance:.62}],[2,'radio','m6_debut'],[32,'maree','E',120,14,[.98,.02,0],{avance:.6}],[60,'assaut',2],[61,'cor'],[62,'maree','E',150,14,[.97,.03,0],{avance:.6}],[74,'percee',16,3.5],[94,'assaut',3],[95,'maree','E',220,16,[.97,.03,0],{avance:.6}]]},
  // ---------- 3. L'eau
  {ty:'sortie',nom:'La pondeuse',txt:'Une bête énorme traverse la plaine, et elle pond. Casse les œufs avant qu’ils éclosent. Elle, laisse-la passer.',ouie:9,oeufs:1,h:[4.5,5.2],jetons:3,cad:.95,deg:.72,repli:12,sc:[[0,'pondeuse',[[-236,60],[-150,72],[-96,20],[-104,-64],[-150,-150],[-236,-190]],3,{eclot:62}],[0,'site',262,132,{n:60,g:3}],[1,'radio','m7_debut'],[26,'site',290,150,{n:70,g:3,m:[.94,.04,.02],eveil:1}]]},
  {ty:'sortie',nom:'La colonne',txt:'Quatre cents fourmis en file indienne, à l’ouest. Une file, ça se prend de côté.',ouie:12,h:[2.5,3.4],jetons:3,cad:.92,deg:.80,repli:12,sc:[[0,'colonne',420,54,[.96,.03,.01]],[1.5,'radio','m8_debut']]},
  {ty:'assaut',brief:'m9_brief',fr:['N','NO','NE'],nom:'Le nord descend',txt:'Trois cols, une seule direction. Deux colosses ferment la marche.',ouie:16,h:[9.9,10.9],colosses:2,jetons:4,cad:.86,deg:.84,repli:16,eau:1,sc:[
    [0,'maree','N',320,24,O1,{avance:.55}],[2,'radio','m9_debut'],[16,'maree','NO',200,16,O1,{avance:.55}],[44,'maree','NE',250,16,[.98,.02,0],{avance:.55}],[52,'acides','N',10],[72,'assaut',2],[73,'cor'],[74,'maree','N',400,20,[.97,.02,.01],{avance:.55}],[80,'colosses','NO',1,.5],[96,'percee',40,4],[106,'maree','NE',320,16,[.97,.03,0],{avance:.55}],[128,'assaut',3],[129,'cor'],[130,'colosses','NE',1,.5],[131,'phalange','N',7,420,14],[142,'maree','NO',340,16,[.96,.03,.01],{avance:.55}]]},
  // ---------- 4. Le poste
  {ty:'sortie',nom:'La couvée',txt:'Trois pontes à la sortie du défilé, et des gardes. L’éclosion n’attendra pas.',ouie:20,oeufs:1,h:[7.6,8.4],jetons:4,cad:.84,deg:.86,repli:14,sc:[[0,'site',84,142,{pontes:3,eclot:95,n:270,m:[.94,.04,.02]}],[1,'radio','m10_debut'],[34,'site',62,168,{n:130,g:3,m:[.94,.05,.01],eveil:1}],[62,'site',100,150,{n:150,g:3,m:[.93,.05,.02],eveil:1}]]},
  {ty:'sortie',nom:'Sous la pluie',txt:'Il ne pleut jamais ici. Un colosse monte la garde devant trois pontes.',ouie:26,oeufs:1,h:[6.9,7.6],colosses:1,jetons:4,cad:.82,deg:.88,repli:14,sc:[[0,'dormeur','SO'],[0,'site',206,152,{pontes:3,eclot:110,n:330,m:[.94,.03,.03]}],[1,'radio','m11_debut'],[36,'site',232,170,{n:160,g:3,m:[.94,.04,.02],eveil:1}],[70,'site',184,170,{n:180,g:3,m:[.92,.05,.03],eveil:1}]]},
  {ty:'assaut',brief:'m12_brief',fr:['S','SO','SE'],nom:'Toute la plaine',txt:'Huit mille, sur un sol plat, jusqu’à l’horizon. Le Comptoir a envoyé un formulaire.',ouie:34,h:[2.4,3.7],colosses:4,jetons:4,cad:.78,deg:.90,sc:[
    [0,'maree','S',760,30,O1,{avance:.5,larg:1.3}],[2,'radio','m12_debut'],[14,'maree','SO',480,22,O1,{avance:.5}],[30,'colosses','S',1,.45],[48,'maree','SE',560,20,[.98,.02,0],{avance:.5}],[60,'acides','S',18],[84,'assaut',2],[85,'cor'],[86,'maree','S',900,24,[.97,.025,.005],{avance:.52,larg:1.3}],[92,'colosses','SO',1,.48],[106,'percee',60,4],[116,'phalange','SE',9,560,16],[150,'assaut',3],[151,'cor'],[152,'maree','SO',760,20,[.96,.03,.01],{avance:.52}],[158,'colosses','S',2,.5],[164,'maree','S',1300,26,[.96,.03,.01],{avance:.54,larg:1.4}],[176,'maree','SE',640,18,[.96,.03,.01],{avance:.54}]]},
  // ---------- 5. La derniere escorte
  {ty:'sortie',nom:'Le grand cratère',txt:'Au sud-est, quelque chose avale les camions. Tout ce qui vit autour l’a compris : ne reste pas près du bord.',ouie:44,h:[11.4,12.2],jetons:4,cad:.80,deg:.90,repli:14,sc:[[0,'site',136,150,{n:440,g:6,m:[.94,.04,.02],fourmilion:1}],[1,'radio','m13_debut'],[26,'site',112,172,{n:240,g:4,m:[.93,.05,.02],eveil:1}],[56,'site',160,172,{n:280,g:4,m:[.92,.05,.03],eveil:1}]]},
  {ty:'sortie',nom:'La mère',txt:'Celle qui pond, avec sa garde et deux colosses. Cette fois, on la finit.',ouie:58,oeufs:1,h:[5.2,6.2],colosses:3,jetons:4,cad:.78,deg:.90,repli:14,sc:[[0,'dormeur','NO'],[0,'dormeur','NE'],[0,'pondeuse',[[60,-236],[34,-170],[-20,-150],[-60,-128],[0,-112],[52,-132],[10,-160]],4,{eclot:52,tuer:1}],[0,'site',2,164,{n:480,m:[.92,.05,.03]}],[1,'radio','m14_debut'],[34,'site',330,176,{n:260,g:4,m:[.93,.05,.02],eveil:1}],[66,'site',30,176,{n:300,g:4,m:[.92,.05,.03],eveil:1}]]},
  {ty:'assaut',brief:'m15_brief',fr:['N','NO','NE'],nom:'La vieille',txt:'Tout ce qui dormait dans la montagne, et celle qui l’a pondu.',ouie:90,h:[8.3,9.6],colosses:7,jetons:4,cad:.74,deg:.90,reine:1,sc:[
    [0,'alerte'],[0,'maree','N',1150,34,[.98,.02,0],{avance:.48,larg:1.4}],[3,'radio','m15_debut'],[8,'maree','NO',700,24,O1,{avance:.48}],[18,'colosses','N',2,.42],[46,'maree','NE',800,24,[.97,.025,.005],{avance:.5}],[62,'acides','N',22],[82,'assaut',2],[83,'cor'],[84,'maree','N',1300,28,[.97,.02,.01],{avance:.5,larg:1.4}],[92,'colosses','NO',2,.5],[104,'percee',80,5],[110,'maree','NO',850,20,[.96,.03,.01],{avance:.52}],[118,'maree','NE',850,20,[.96,.03,.01],{avance:.52}],[146,'assaut',3],[147,'cor'],[186,'reine'],[152,'maree','N',1500,34,[.96,.03,.01],{avance:.52,larg:1.4}],[160,'colosses','NE',1,.5],[176,'phalange','NO',10,800,18],[190,'maree','NE',900,22,[.95,.04,.01],{avance:.54}],[204,'colosses','N',2,.5],[214,'maree','N',1400,30,[.95,.04,.01],{avance:.55,larg:1.4}]]},
],NG=BATAILLES.length;
// Le nombre d'abord : a partir du deuxieme assaut, un tiers de plus, chacune un peu plus fragile (k, dans 90-partie)
BATAILLES.forEach((B,g)=>{if(B.ty==='assaut'&&g>7)for(const s of B.sc){const q=s[1]==='maree'?3:s[1]==='phalange'?4:0;if(q)s[q]=round(s[q]*1.34/10)*10}});
const chapitre=g=>floor(g/3),capVers=(a,d)=>[sin(a*PI/180)*d,-cos(a*PI/180)*d],sortie=g=>BATAILLES[g]?.ty==='sortie';
// Encore une armee, par le meme front, plus lourde a chaque fois
const encoreSc=(g,n)=>{const F=BATAILLES[g].fr||['N'],e=chapitre(g),x=[.98-.01*e,.02+.008*e,e>1?.01:0],q=[30,110,330,560,850][e]+[10,50,170,250,330][e]*n,V=()=>choix(F),L=[[0,'cor'],[0,'maree',F[0],round(q),16,x,{avance:.66}],[16,'maree',V(),round(q*.7),14,x,{avance:.66}]];if(e>0)L.push([26,'percee',6+16*e,4]);if(e>1)L.push([8,'colosses',V(),1+(n>1?1:0),.5],[20,'acides',V(),6+3*e]);return L.sort((a,b)=>a[0]-b[0])};

// ===== 64-maree.js
// L'armee lointaine. Des milliers de fourmis descendent des cols, a plus d'un kilometre, bien avant d'entrer sur la plaine jouable.
// Chacune existe : la carte graphique et le jeu calculent la meme position, un tir au loin en tue vraiment, et celles qui arrivent
// au bord de la plaine naissent a l'endroit exact ou on les voyait.
const VOIES={"N":{"l":1529,"w":62,"p":[[60,-1720],[61.5,-1704],[63.2,-1688],[64.9,-1672],[66.7,-1656],[68.4,-1640],[70.2,-1624],[71.9,-1608],[73.7,-1592],[75.4,-1576],[77,-1560],[78.7,-1543.9],[80.3,-1527.9],[81.8,-1511.9],[83.3,-1495.9],[84.7,-1479.9],[86.1,-1463.8],[87.3,-1447.8],[88.5,-1431.7],[89.5,-1415.7],[90.4,-1399.6],[91.2,-1383.5],[91.7,-1367.4],[92,-1351.3],[91.8,-1335.2],[91.1,-1319.2],[90,-1303.1],[88.5,-1287.1],[86.6,-1271.1],[84.3,-1255.2],[81.8,-1239.3],[79.1,-1223.4],[76.2,-1207.6],[73.4,-1191.7],[70.6,-1175.9],[68,-1160],[65.7,-1144.1],[63.8,-1128.1],[62.4,-1112],[61.8,-1096],[62,-1079.9],[63.3,-1063.8],[65.7,-1047.9],[69,-1032.2],[73.1,-1016.6],[77.7,-1001.2],[82.8,-985.9],[88.1,-970.7],[93.4,-955.5],[98.5,-940.3],[103.2,-924.9],[107.2,-909.3],[110.2,-893.5],[112,-877.5],[112,-861.4],[110.4,-845.4],[107.4,-829.6],[103.3,-814],[98.2,-798.8],[92.4,-783.8],[86,-769],[79.3,-754.4],[72.3,-739.9],[65.2,-725.4],[58.1,-711],[51.2,-696.5],[44.6,-681.8],[38.5,-666.9],[33,-651.7],[27.3,-636.7],[21.3,-621.7],[15.3,-606.8],[9.2,-591.9],[3.2,-577],[-2.6,-562],[-8,-546.8],[-12.8,-531.5],[-17,-515.9],[-20.1,-500.1],[-21.8,-484.1],[-21.7,-468.1],[-19.4,-452.1],[-15.4,-436.5],[-10.2,-421.3],[-4.2,-406.4],[2.3,-391.7],[9,-377],[15.5,-362.3],[21.3,-347.3],[25.6,-331.8],[27.7,-315.9],[28.1,-299.8],[27.2,-283.7],[25.1,-267.8],[22.4,-251.9],[20,-236]]},"NO":{"l":1261,"w":44,"p":[[-850,-1280],[-843.6,-1268.4],[-837.3,-1256.7],[-831,-1245],[-824.6,-1233.3],[-818.3,-1221.7],[-812,-1210],[-805.7,-1198.3],[-799.4,-1186.6],[-793,-1175],[-786.7,-1163.3],[-780.4,-1151.6],[-774,-1140],[-767.7,-1128.3],[-761.3,-1116.7],[-754.9,-1105],[-748.5,-1093.4],[-742.1,-1081.8],[-735.6,-1070.2],[-729.2,-1058.6],[-722.7,-1047],[-716.2,-1035.4],[-709.6,-1023.9],[-703,-1012.4],[-696.4,-1000.9],[-689.7,-989.4],[-682.9,-978],[-676,-966.6],[-669.2,-955.3],[-662.2,-943.9],[-655.3,-932.6],[-648.2,-921.4],[-641.2,-910.1],[-634,-899],[-626.8,-887.8],[-619.5,-876.7],[-612.2,-865.6],[-604.8,-854.6],[-597.4,-843.6],[-589.9,-832.7],[-582.3,-821.7],[-574.7,-810.8],[-567.1,-800],[-559.4,-789.2],[-551.6,-778.4],[-543.7,-767.7],[-535.7,-757.2],[-527.6,-746.7],[-519.4,-736.2],[-511.1,-725.8],[-502.8,-715.5],[-494.4,-705.1],[-486.1,-694.8],[-477.7,-684.5],[-469.4,-674.2],[-461.1,-663.8],[-452.8,-653.4],[-444.6,-643],[-436.6,-632.5],[-428.6,-621.8],[-420.8,-611.1],[-413.2,-600.2],[-405.8,-589.2],[-398.6,-578.1],[-391.5,-566.8],[-384.6,-555.5],[-377.7,-544.1],[-370.9,-532.7],[-364.2,-521.3],[-357.4,-509.9],[-350.5,-498.5],[-343.5,-487.2],[-336.3,-476.1],[-328.9,-465.1],[-321.2,-454.3],[-313.1,-443.7],[-304.7,-433.4],[-296,-423.4],[-287.1,-413.6],[-278,-403.9],[-268.7,-394.4],[-259.4,-385],[-250,-375.6],[-240.7,-366.1],[-231.4,-356.6],[-222.4,-346.9],[-213.6,-336.9],[-205.3,-326.5],[-197.5,-315.8],[-190,-304.8],[-182.9,-293.6],[-176.1,-282.3],[-169.4,-270.8],[-163,-259.2],[-156.6,-247.5],[-150,-236]]},"NE":{"l":1311,"w":44,"p":[[1010,-1230],[1001.5,-1219.1],[993.1,-1208.2],[984.7,-1197.2],[976.3,-1186.3],[967.9,-1175.3],[959.5,-1164.3],[951.1,-1153.4],[942.7,-1142.4],[934.3,-1131.5],[925.9,-1120.5],[917.5,-1109.6],[909,-1098.7],[900.6,-1087.8],[892.1,-1076.9],[883.6,-1066],[875.1,-1055.2],[866.5,-1044.3],[857.9,-1033.5],[849.3,-1022.8],[840.6,-1012],[831.9,-1001.3],[823.1,-990.7],[814.3,-980.1],[805.3,-969.6],[796.3,-959.2],[787,-948.9],[777.6,-938.8],[768.1,-928.8],[758.5,-918.9],[748.7,-909.1],[738.9,-899.5],[729,-889.9],[719,-880.3],[709,-870.8],[699,-861.3],[689.1,-851.7],[679.2,-842.1],[669.4,-832.4],[659.7,-822.5],[650.2,-812.5],[640.8,-802.4],[631.7,-792],[622.9,-781.4],[614.3,-770.6],[605.9,-759.6],[597.8,-748.4],[589.9,-737.2],[582,-725.8],[574.3,-714.3],[566.7,-702.8],[559,-691.3],[551.4,-679.9],[543.6,-668.4],[535.8,-657.1],[527.8,-645.8],[519.6,-634.8],[511.1,-623.9],[502.3,-613.2],[493.1,-602.9],[483.7,-592.8],[474,-583],[464,-573.5],[453.9,-564.1],[443.5,-554.9],[433.1,-545.9],[422.6,-537],[412,-528.1],[401.4,-519.3],[390.7,-510.5],[380.1,-501.7],[369.6,-492.8],[359.2,-483.7],[348.9,-474.4],[338.9,-465],[329,-455.3],[319.2,-445.6],[309.5,-435.8],[299.8,-426],[290.2,-416.1],[280.7,-406.1],[271.3,-396],[262,-385.8],[252.8,-375.5],[243.8,-365],[234.9,-354.5],[226.2,-343.7],[217.8,-332.8],[209.7,-321.6],[201.9,-310.2],[194.4,-298.7],[187,-287],[179.7,-275.3],[172.5,-263.5],[165.3,-251.7],[158,-240]]},"E":{"l":1104,"w":11,"p":[[1290,-214],[1278.9,-210.5],[1267.9,-206.8],[1256.9,-203],[1245.9,-199.3],[1234.9,-195.5],[1223.9,-191.8],[1212.9,-188],[1201.9,-184.4],[1190.8,-180.7],[1179.8,-177.1],[1168.7,-173.6],[1157.6,-170.2],[1146.5,-166.8],[1135.3,-163.6],[1124.1,-160.4],[1112.9,-157.4],[1101.6,-154.6],[1090.3,-152.1],[1078.9,-149.8],[1067.4,-148],[1055.8,-146.7],[1044.2,-145.8],[1032.6,-145.2],[1021,-145],[1009.4,-145],[997.8,-145.2],[986.2,-145.5],[974.5,-145.8],[962.9,-146.1],[951.3,-146.2],[939.7,-146],[928.1,-145.5],[916.5,-144.5],[905,-142.9],[893.6,-140.6],[882.4,-137.4],[871.4,-133.7],[860.6,-129.3],[850,-124.6],[839.5,-119.6],[829.1,-114.3],[818.8,-109.1],[808.4,-103.8],[797.9,-98.8],[787.3,-94.2],[776.3,-90.2],[765.2,-87.1],[753.7,-85.1],[742.1,-84.5],[730.5,-85.1],[719,-86.6],[707.5,-88.7],[696.2,-91.1],[684.8,-93.5],[673.4,-95.6],[661.8,-97],[650.2,-97.2],[638.7,-95.7],[627.7,-92.1],[617.4,-86.7],[607.6,-80.4],[598.4,-73.4],[589.3,-66.2],[580.1,-59],[570.7,-52.2],[560.6,-46.5],[549.7,-42.4],[538.2,-40.9],[526.6,-41.6],[515.2,-43.8],[504,-46.7],[492.8,-50],[481.6,-53.1],[470.3,-55.6],[458.7,-56.5],[447.2,-55],[436.3,-51.1],[426,-45.7],[416.2,-39.5],[406.6,-32.9],[396.9,-26.5],[386.8,-20.8],[375.9,-16.8],[364.4,-15.8],[352.9,-17.8],[342,-21.6],[331.3,-26.2],[320.6,-30.9],[309.7,-34.6],[298.2,-35.9],[286.7,-34.2],[275.6,-30.6],[264.9,-26.1],[254.5,-20.9],[244,-16]]},"SE":{"l":1357,"w":54,"p":[[810,1420],[804.8,1406.7],[799.7,1393.3],[794.7,1380],[789.7,1366.6],[784.7,1353.2],[779.7,1339.8],[774.6,1326.5],[769.6,1313.1],[764.5,1299.7],[759.4,1286.4],[754.3,1273],[749.1,1259.7],[743.9,1246.4],[738.7,1233.1],[733.3,1219.9],[728,1206.6],[722.5,1193.4],[717,1180.3],[711.4,1167.1],[705.6,1154],[699.8,1141],[693.8,1128],[687.6,1115.1],[681.3,1102.3],[674.8,1089.6],[668.1,1077],[661.3,1064.4],[654.4,1051.9],[647.4,1039.5],[640.3,1027.1],[633.1,1014.7],[625.8,1002.4],[618.5,990.2],[611.1,977.9],[603.7,965.7],[596.2,953.5],[588.8,941.3],[581.3,929.1],[573.9,916.9],[566.5,904.7],[559.1,892.5],[551.8,880.2],[544.6,867.9],[537.4,855.5],[530.4,843.1],[523.3,830.7],[516.4,818.2],[509.4,805.7],[502.5,793.2],[495.6,780.7],[488.7,768.2],[481.8,755.7],[474.8,743.2],[467.9,730.7],[460.8,718.3],[453.7,705.9],[446.5,693.5],[439.3,681.3],[431.9,669],[424.3,656.9],[416.7,644.8],[408.8,632.9],[400.9,621],[392.7,609.3],[384.5,597.6],[376.2,586],[367.7,574.5],[359.3,562.9],[350.8,551.5],[342.3,540],[333.8,528.5],[325.3,517],[316.9,505.5],[308.5,493.9],[300.3,482.2],[292.3,470.4],[284.4,458.5],[276.6,446.5],[268.9,434.4],[261.3,422.3],[253.9,410.1],[246.4,397.9],[239.1,385.7],[231.8,373.4],[224.5,361.1],[217.2,348.8],[209.9,336.5],[202.6,324.3],[195.2,312],[188,299.7],[180.7,287.4],[173.5,275.1],[166.3,262.7],[159.2,250.4],[152,238]]},"S":{"l":1348,"w":66,"p":[[34,1560],[32.3,1545.9],[30.4,1531.8],[28.5,1517.8],[26.5,1503.7],[24.5,1489.7],[22.5,1475.7],[20.5,1461.6],[18.5,1447.6],[16.6,1433.5],[14.8,1419.4],[12.9,1405.4],[11.2,1391.3],[9.5,1377.2],[7.9,1363.1],[6.4,1349],[5,1334.9],[3.8,1320.7],[2.6,1306.6],[1.6,1292.4],[0.9,1278.3],[0.3,1264.1],[0,1249.9],[0.1,1235.7],[0.7,1221.5],[1.8,1207.4],[3.3,1193.3],[5.2,1179.2],[7.4,1165.2],[10,1151.3],[12.7,1137.3],[15.6,1123.4],[18.6,1109.6],[21.7,1095.7],[24.8,1081.9],[27.8,1068],[30.6,1054.1],[33.2,1040.2],[35.6,1026.2],[37.5,1012.1],[39,998],[40,983.8],[40.2,969.7],[39.7,955.5],[38.3,941.4],[36.1,927.4],[33.1,913.5],[29.5,899.8],[25.5,886.2],[21,872.7],[16.3,859.3],[11.3,846],[6.3,832.8],[1.2,819.5],[-3.7,806.2],[-8.5,792.8],[-12.9,779.4],[-16.8,765.7],[-20.1,751.9],[-22.5,737.9],[-23.8,723.8],[-23.8,709.6],[-22.5,695.5],[-20.2,681.5],[-16.8,667.7],[-12.8,654.1],[-8.1,640.7],[-3.1,627.5],[2.2,614.3],[7.5,601.2],[12.8,588],[17.8,574.7],[22.3,561.3],[26.1,547.6],[28.8,533.7],[30,519.5],[29.5,505.4],[27.6,491.3],[24.6,477.5],[20.6,463.8],[16,450.4],[10.9,437.2],[5.5,424.1],[0,411],[-5.2,397.8],[-10,384.4],[-13.9,370.8],[-16.4,356.8],[-17.5,342.7],[-17.7,328.5],[-17.1,314.3],[-15.8,300.2],[-14.1,286.1],[-12,272.1],[-9.8,258.1],[-8,244]]},"SO":{"l":1377,"w":54,"p":[[-1000,1330],[-992.2,1317.8],[-984.5,1305.5],[-976.8,1293.2],[-969.1,1280.9],[-961.5,1268.6],[-953.8,1256.3],[-946.1,1244],[-938.4,1231.7],[-930.7,1219.4],[-923,1207.2],[-915.3,1194.9],[-907.5,1182.7],[-899.7,1170.4],[-891.9,1158.2],[-884.1,1146],[-876.2,1133.8],[-868.3,1121.7],[-860.4,1109.5],[-852.4,1097.5],[-844.3,1085.4],[-836.2,1073.4],[-828,1061.4],[-819.7,1049.6],[-811.3,1037.7],[-802.8,1026],[-794.3,1014.3],[-785.7,1002.6],[-777,991],[-768.3,979.4],[-759.5,967.8],[-750.7,956.3],[-741.8,944.9],[-732.8,933.5],[-723.9,922.1],[-714.8,910.8],[-705.7,899.5],[-696.6,888.2],[-687.4,877],[-678.2,865.8],[-669,854.6],[-659.7,843.5],[-650.4,832.4],[-641.1,821.3],[-631.6,810.2],[-622.1,799.3],[-612.4,788.6],[-602.6,777.9],[-592.7,767.3],[-582.7,756.8],[-572.6,746.3],[-562.6,735.9],[-552.4,725.5],[-542.3,715.1],[-532.3,704.7],[-522.3,694.2],[-512.3,683.7],[-502.5,673],[-492.9,662.2],[-483.4,651.2],[-474.1,640.1],[-465,628.8],[-456.2,617.3],[-447.5,605.7],[-439,593.9],[-430.6,582.1],[-422.3,570.2],[-414.2,558.2],[-406,546.2],[-398,534.2],[-389.9,522.1],[-381.7,510.1],[-373.6,498.2],[-365.3,486.3],[-356.8,474.5],[-348.2,462.9],[-339.3,451.4],[-330.3,440.1],[-321,428.9],[-311.7,417.8],[-302.3,406.8],[-292.7,395.9],[-283.1,385],[-273.6,374.1],[-264,363.2],[-254.5,352.3],[-245.1,341.2],[-236,330],[-227,318.5],[-218.3,307],[-209.7,295.3],[-201.2,283.5],[-192.9,271.7],[-184.6,259.8],[-176.3,247.9],[-168,236]]},"O":{"l":1185,"w":50,"p":[[-1400,-130],[-1387.5,-129.3],[-1375.1,-128.7],[-1362.6,-128.2],[-1350.1,-127.7],[-1337.7,-127.2],[-1325.2,-126.8],[-1312.7,-126.3],[-1300.3,-125.8],[-1287.8,-125.2],[-1275.3,-124.7],[-1262.9,-124],[-1250.4,-123.4],[-1238,-122.7],[-1225.5,-121.9],[-1213.1,-121.1],[-1200.6,-120.2],[-1188.2,-119.2],[-1175.7,-118.2],[-1163.3,-117],[-1150.9,-115.6],[-1138.5,-114.2],[-1126.2,-112.5],[-1113.8,-110.6],[-1101.6,-108.4],[-1089.4,-105.8],[-1077.3,-102.7],[-1065.3,-99.3],[-1053.3,-95.6],[-1041.5,-91.7],[-1029.7,-87.5],[-1018,-83.2],[-1006.4,-78.7],[-994.8,-74.2],[-983.1,-69.7],[-971.5,-65.2],[-959.8,-60.8],[-948.1,-56.6],[-936.2,-52.7],[-924.3,-49],[-912.2,-45.8],[-900.1,-43.1],[-887.8,-41],[-875.4,-39.6],[-862.9,-39.1],[-850.4,-39.4],[-838,-40.4],[-825.6,-42.1],[-813.3,-44.2],[-801.1,-46.7],[-788.9,-49.5],[-776.8,-52.4],[-764.7,-55.4],[-752.6,-58.2],[-740.4,-60.9],[-728.1,-63.3],[-715.8,-65],[-703.4,-66.2],[-690.9,-66.5],[-678.4,-65.8],[-666.1,-64.1],[-653.9,-61.4],[-641.9,-58],[-630.1,-54.1],[-618.4,-49.6],[-606.9,-44.9],[-595.4,-39.9],[-584,-34.8],[-572.6,-29.7],[-561.2,-24.7],[-549.7,-19.9],[-538,-15.5],[-526.2,-11.6],[-514.1,-8.4],[-501.8,-6.3],[-489.4,-5.3],[-476.9,-5.4],[-464.5,-6.4],[-452.1,-8.2],[-439.9,-10.5],[-427.7,-13.4],[-415.7,-16.5],[-403.6,-19.7],[-391.5,-22.9],[-379.4,-25.8],[-367.2,-28.2],[-354.8,-29.7],[-342.3,-30.1],[-329.9,-29.5],[-317.4,-28.4],[-305.1,-26.7],[-292.8,-24.5],[-280.6,-22],[-268.4,-19.3],[-256.2,-16.5],[-244,-14]]}};for(const V of Object.values(VOIES)){const [x,z]=V.p[V.p.length-1];V.cap=(atan2(x,-z)*180/PI+360)%360}
const NV=Object.keys(VOIES),NMAR=30000,NPV=96;
const VS_MAREE=`in vec4 iA,iB;in vec4 aX,couleur;uniform sampler2D tVoie;uniform float voL[8];out vec3 vCo;out float vBr;
vec4 voie(float n,float u){return texture(tVoie,vec2((clamp(u,0.,1.)*${NPV-1}.+.5)/${NPV}.,(n+.5)/8.));}
void placer(vec3 p,vec3 n){
  float L=voL[int(iA.w+.5)],s=iA.y<.01?iA.x:min(iA.y*(temps-iA.x),L),u=s/L,g=iB.x,vit=s<L&&iA.y>.01?1.:.0;vec4 q=voie(iA.w,u),q2=voie(iA.w,min(1.,u+5./L)),q0=voie(iA.w,max(0.,u-5./L));
  vec2 d=normalize(q2.xy-q0.xy+1e-4),l=vec2(-d.y,d.x);float o=iA.z*q.z+sin(s*.021+g*41.)*q.z*.15+sin(s*.057+g*97.)*min(2.,q.z*.09);vec2 xz=q.xy+l*o;xz=mix(xz,clamp(xz,-246.,246.),smoothstep(.93,1.,u));
  float D=distance(xz,oeil.xz),e=iB.y*(1.+.95*smoothstep(250.,1100.,D));vec3 N=normaleSol(xz,3.5),f=normalize(vec3(d.x,0.,d.y)+l.x*0.);f=normalize(f-N*dot(N,f));vec3 r=cross(N,f);
  // Les pattes battent, le corps tangue : de loin, cela suffit a grouiller
  int k=int(aX.z+.5);float ph=(s*.32+g*17.+temps*(1.-vit)*.6)*6.2832;if(k>=10){float c=mod(float(k-10)*.25,2.);p.z+=sin(ph+c*3.14)*.42*(1.-clamp(p.y*.6,0.,.8));}p.y+=abs(sin(ph))*.07;
  bool vu=iB.w>.5&&s>0.;gP=vu?vec3(xz.x,haut(xz),xz.y)+(r*p.x+N*p.y+f*p.z)*e:vec3(0.,-9999.,0.);gN=normalize(r*n.x+N*n.y+f*n.z);vCo=couleur.rgb;vBr=.72+.6*fract(g*7.31);}`;
class Maree{
  constructor(scene){
    const t=this.tab=new Float32Array(NPV*8*4),L=this.L=new Float32Array(8);NV.forEach((k,j)=>{const V=VOIES[k];L[j]=V.l;V.p.forEach(([x,z],i)=>{const u=i/(NPV-1),o=(i+j*NPV)*4;t[o]=x;t[o+1]=z;t[o+2]=mix(min(26,V.w*.8+1),V.w,rampe(u,.05,.8));t[o+3]=0})});
    // Point des voies le plus proche du centre, largeur comprise : en deca, aucune fourmi lointaine
    let bo=1e9;NV.forEach((_,j)=>{for(let i=0;i<NPV;i++){const u=i/(NPV-1),q=this.lire(j,u,MA1),a=this.lire(j,min(1,u+5/L[j]),MA2),b=this.lire(j,max(0,u-5/L[j]),MA3),l=hypot(a[0]-b[0],a[1]-b[1])||1,dx=(a[0]-b[0])/l,dz=(a[1]-b[1])/l,w=rampe(u,.93,1);for(let k=-5;k<=5;k++){const e=k/5*(1.7*q[2]+5+q[2]*.1),X=q[0]-dz*e,Z=q[1]+dx*e;bo=min(bo,max(abs(mix(X,lim(X,-246,246),w)),abs(mix(Z,lim(Z,-246,246),w))))}}});this.bord=max(80,bo-6);
    const tx=new T.DataTexture(t,NPV,8,T.RGBAFormat,T.FloatType);tx.minFilter=tx.magFilter=T.LinearFilter;tx.needsUpdate=true;
    const m=M.ouvriere.lods[M.ouvriere.lods.length-1],g=new T.InstancedBufferGeometry();g.setIndex(m.index);for(const k of ['position','normal','aX','couleur'])g.setAttribute(k,m.a[k]);
    this.A=new Float32Array(NMAR*4);this.B=new Float32Array(NMAR*4);this.bA=new T.InstancedBufferAttribute(this.A,4);this.bB=new T.InstancedBufferAttribute(this.B,4);for(const b of [this.bA,this.bB])b.setUsage(T.DynamicDrawUsage);g.setAttribute('iA',this.bA);g.setAttribute('iB',this.bB);g.instanceCount=0;this.g=g;
    const r=matiere({nom:'maree',ombre:false,u:{tVoie:{value:tx},voL:{value:L}},vs:VS_MAREE,vp:'placer(position,normal)',fs:'in vec3 vCo;in float vBr;',fm:'alb=pow(max(vCo,vec3(0.)),vec3(2.2))*vBr*.30;rug=.92;F0=.02;',fin:'gl_FragColor.rgb=brumer(alb*(soleilC*.55*max(0.,dot(NN,soleilDir)*.6+.4)+cielC*.7)*(.55+.45*NN.y),vMonde);'});this.m=new T.Mesh(g,r.m);this.m.frustumCulled=false;scene.add(this.m);
    this.X=new Float32Array(NMAR);this.Y=new Float32Array(NMAR);this.Z=new Float32Array(NMAR);this.PV=new Float32Array(NMAR);this.Co=new Int16Array(NMAR);this.Ty=new Uint8Array(NMAR);this.Re=new Uint8Array(NMAR);this.libre=[];this.vider();
  }
  vider(){this.n=0;this.viv=0;this.res=0;this.libre.length=0;this.B.fill(0);this.bA.needsUpdate=this.bB.needsUpdate=true;this.g.instanceCount=0;this.tic=0;this.Mx=this.My=this.Mz=0;this.loin=9999}
  // Meme calcul que la carte graphique
  lire(j,u,o){const a=lim(u,0,1)*(NPV-1),i=min(NPV-2,a|0),k=a-i,q=(i+j*NPV)*4,t=this.tab;o[0]=mix(t[q],t[q+4],k);o[1]=mix(t[q+1],t[q+5],k);o[2]=mix(t[q+2],t[q+6],k);return o}
  position(i,t=U.temps.value){const o=i*4,A=this.A,j=A[o+3]|0,L=this.L[j],s=A[o+1]<.01?A[o]:min(A[o+1]*(t-A[o]),L),u=s/L,g=this.B[o],q=this.lire(j,u,MA1),a=this.lire(j,min(1,u+5/L),MA2),b=this.lire(j,max(0,u-5/L),MA3);let dx=a[0]-b[0]+1e-4,dz=a[1]-b[1]+1e-4;const l=1/hypot(dx,dz);dx*=l;dz*=l;const e=A[o+2]*q[2]+sin(s*.021+g*41)*q[2]*.15+sin(s*.057+g*97)*min(2,q[2]*.09);const X=q[0]-dz*e,Z=q[1]+dx*e,w=rampe(u,.93,1);MA4[0]=mix(X,lim(X,-246,246),w);MA4[1]=mix(Z,lim(Z,-246,246),w);MA4[2]=dx;MA4[3]=dz;MA4[4]=s/L;return MA4}
  // n fourmis sur la voie k, qui arrivent au bord de la plaine entre o.arrive et o.arrive + d secondes. m : melange [ouvrieres, soldates, acideuses]
  // o.attend : elles ne marchent pas, elles attendent sur la pente entre ces deux parts du chemin
  lancer(k,n,d,m=[1,0,0],o={}){
    const j=NV.indexOf(k),t=U.temps.value,L=this.L[j],vi=o.vit??13,co=o.coh??0;let f=0;for(let q=0;q<n;q++){let i=this.libre.pop();if(i===undefined){if(this.n>=NMAR)break;i=this.n++}const u=random(),e=u<m[0]?0:u<m[0]+m[1]?1:2,v=vi*(e===1?.9:1)*hasard(.96,1.04),b=i*4;
      const r=o.rang?floor(random()*o.rang)/o.rang*d+random()*.5:random()*d;this.A[b]=o.attend?mix(o.attend[0],o.attend[1],random()**.8)*L:t+r+(o.arrive??0)-(o.arrive!==undefined?L/v:(o.avance||0)*L/v);this.A[b+1]=o.attend?0:v;this.Re[i]=o.attend?o.lot||1:0;if(o.attend)this.res++;this.A[b+2]=(o.lat??0)+(random()+random()-1)*(o.larg??1);this.A[b+3]=j;this.B[b]=random();this.B[b+1]=ESP[e].ech*(e===1?1.75:e===2?1.12:1)*hasard(.86,1.14);this.B[b+2]=e;this.B[b+3]=1;this.Ty[i]=e;this.PV[i]=ESP[e].pv*G_ESSAIM.force;this.Co[i]=co;this.X[i]=0;this.Z[i]=-9999;this.Y[i]=-9999;f++}
    this.viv+=f;this.bA.needsUpdate=this.bB.needsUpdate=true;this.g.instanceCount=this.n;return f;
  }
  // La reserve se met en marche
  liberer(lot,vit=17){let n=0;const t=U.temps.value,L=[];for(let i=0;i<this.n;i++){const o=i*4;if(this.B[o+3]<.5||this.Re[i]!==lot)continue;const v=vit*hasard(.95,1.05);this.A[o]=t-this.A[o]/v+hasard(0,3);this.A[o+1]=v;this.Re[i]=0;this.res--;n++}this.bA.needsUpdate=true;return n}
  oter(i){if(this.B[i*4+3]<.5)return;if(this.Re[i]){this.Re[i]=0;this.res--}this.B[i*4+3]=0;this.libre.push(i);this.viv--;this.X[i]=0;this.Z[i]=-9999;this.Y[i]=-9999;this.sale=1}
  // Les positions sont revues par quarts ; celles qui touchent au bord entrent sur la plaine
  maj(dt){
    const n=this.n;if(!n)return;const p=this.tic++%4,t=U.temps.value;let sx=0,sy=0,sz=0,k=0,b=1e9;const J=G_J.p;
    for(let i=p;i<n;i+=4){if(this.B[i*4+3]<.5)continue;const o=i*4,v=this.A[o+1],s=v<.01?this.A[o]:v*(t-this.A[o]);if(s<=0)continue;const L=this.L[this.A[o+3]|0];
      if(s>=L-.5){if(G_ESSAIM.viv<CAPVIV){const q=this.position(i,t),e=this.Ty[i],x=lim(q[0],-246,246),z=lim(q[1],-246,246),j=G_ESSAIM.naitre(e,x,z,this.Co[i],{cap:atan2(q[2],q[3])});if(j>=0){fPV[j]=min(fPV[j],fPM[j]*max(.2,this.PV[i]/(ESP[e].pv*G_ESSAIM.force)));fVX[j]=q[2]*9;fVZ[j]=q[3]*9;fAm[j]=1;this.oter(i)}}continue}
      const q=this.position(i,t);this.X[i]=q[0];this.Z[i]=q[1];this.Y[i]=sol(q[0],q[1])+1.2;const d=hypot(q[0]-J.x,q[1]-J.z);if(d<b)b=d;if((i&28)===0){sx+=q[0];sy+=this.Y[i];sz+=q[1];k++}}
    if(k){this.Mx+=(sx/k-this.Mx)*.1;this.My+=(sy/k-this.My)*.1;this.Mz+=(sz/k-this.Mz)*.1}this.loin+=(b-this.loin)*.05;
    // La poussiere que souleve la masse, vue de loin
    this.po=(this.po||0)-dt;if(this.po<0&&this.viv>200){this.po=.05;for(let q=0;q<3;q++){const i=floor(random()*n);if(this.B[i*4+3]>.5&&this.Z[i]>-9000)G_FX.p(FUMEE,this.X[i],this.Y[i]+1,this.Z[i],autour0(2),hasard(1,3.4),autour0(2),hasard(5,9),3,hasard(14,26),.36,.31,.24,.10*(1-.8*U.pluie.value),.3,-.12)}}
  }
  envoyer(){if(this.sale){this.sale=0;this.bB.needsUpdate=true}}
  mort(i,par){if(this.B[i*4+3]<.5)return;const e=this.Ty[i];G_ESSAIM.tues++;G_ESSAIM.surMort?.(-1,ESP[e],{par,reserve:this.Re[i]});this.oter(i)}
  gicler(x,y,z,s=1){G_FX.p(FUMEE,x,y,z,autour0(2),hasard(1,4),autour0(2),hasard(.7,1.3),1.2*s,4.5*s,.20,.21,.05,.55,1);for(let k=0;k<3;k++)G_FX.p(GOUTTE,x,y,z,autour0(7),hasard(3,11),autour0(7),1.1,.28*s,.1,.26,.30,.04,1,.3,20,.03)}
  // Souffle au loin : un vrai trou dans la masse. Renvoie le nombre de mortes
  zone(x,y,z,R,D,o={}){
    if(!this.viv||max(abs(x),abs(z))+R*1.2<this.bord)return 0;let k=0;const R2=(R*1.15)**2,t=U.temps.value;for(let i=0;i<this.n;i++){const dx=this.X[i]-x,dz=this.Z[i]-z;if(dx*dx+dz*dz>R2+900)continue;if(this.B[i*4+3]<.5)continue;const q=this.position(i,t),d=hypot(q[0]-x,(sol(q[0],q[1])+1.2-y)*.8,q[1]-z);if(d>R*1.15)continue;this.PV[i]-=D*(1-.45*d/(R*1.15));if(this.PV[i]<=0){k++;if(random()<.4)this.gicler(q[0],sol(q[0],q[1])+1.5,q[1],1.2);this.mort(i,o.par)}}return k;
  }
  // Rayon contre l'armee lointaine : [distance, indice], du plus proche au plus loin
  ligne(a,d,L,ep=0,mx=1){
    // Une ligne qui reste sur la plaine ne croise jamais l'armee
    if(!this.viv||max(abs(a.x),abs(a.z),abs(a.x+d.x*L),abs(a.z+d.z*L))<this.bord)return VIDE;const R=[],t=U.temps.value;for(let i=0;i<this.n;i++){const x=this.X[i]-a.x,y=this.Y[i]-a.y,z=this.Z[i]-a.z,p=x*d.x+y*d.y+z*d.z;if(p<-6||p>L+8)continue;const e=x*x+y*y+z*z-p*p;if(e>64)continue;const q=this.position(i,t),h=sol(q[0],q[1])+1.1*this.B[i*4+1],X=q[0]-a.x,Y=h-a.y,Z=q[1]-a.z,P=X*d.x+Y*d.y+Z*d.z,E=X*X+Y*Y+Z*Z-P*P,r=1.35*this.B[i*4+1]*(1+.95*rampe(P,250,1100))+ep;if(E<r*r&&P>0&&P<L)R.push([P,i])}
    R.sort((u,v)=>u[0]-v[0]);if(R.length>mx)R.length=mx;return R;
  }
  // Y a-t-il une bete tout pres de ce point ?
  proche(x,y,z,R){for(let i=0;i<this.n;i++){const a=this.X[i]-x,b=this.Z[i]-z;if(a*a+b*b>400)continue;const q=this.position(i);if((q[0]-x)**2+(q[1]-z)**2<(R*1.4)**2&&abs(sol(q[0],q[1])+1.2-y)<R*1.6)return 1}return 0}
  blesser(i,D,par){if(this.B[i*4+3]<.5)return 0;this.PV[i]-=D;const q=this.position(i),y=sol(q[0],q[1])+1.4;this.gicler(q[0],y,q[1]);if(this.PV[i]<=0){this.mort(i,par);return 1}return 0}
}
const MA1=[0,0,0],MA2=[0,0,0],MA3=[0,0,0],MA4=[0,0,0,0,0],VIDE=[];let G_MAREE=null;

// ===== 65-cadavres.js
// Les mortes restent, et elles ont une epaisseur : HC, ajoutee a la surface ou tout le monde marche. Elles roulent en talus, les suivantes
// passent dessus, et celles du fond deviennent de la terre sans que la surface bouge.
const NCA=6000,DOS=[1.42,2.35,1.48];
class Cadavres{
  constructor(){const f=()=>new Float32Array(NCA);this.x=f();this.y=f();this.z=f();this.s=f();this.g=f();this.b=f();this.bl=f();this.t=f();this.q=new Float32Array(NCA*4);this.q0=new Float32Array(NCA*4);this.e=new Uint8Array(NCA);this.m=new Uint16Array(NCA);this.v=new Uint8Array(NCA);this.y0=f();this.k=0;this.n=0;this.vivants=0;this.cases=new Map();this.h=f();this.r=f();this.of=f();this.b0=f();this.pas=new Uint8Array(CN4*CN4);this.neuf=[]}
  vider(){HC.fill(0);this.pas.fill(0);this.neuf.length=0;this.v.fill(0);this.k=0;this.n=0;this.cases.clear();this.vivants=0}
  cle(x,z){return floor((x+256)*.5)+floor((z+256)*.5)*256}
  // Epaisseur d'une morte : une bosse douce ajoutee a la surface ou l'on marche
  bosse(x,z,R,h){const i0=max(1,ceil((x-R-MX)*2-.5)),i1=min(MN-2,floor((x+R-MX)*2-.5)),j0=max(1,ceil((z-R-MX)*2-.5)),j1=min(MN-2,floor((z+R-MX)*2-.5));for(let j=j0;j<=j1;j++)for(let i=i0;i<=i1;i++){const d=((MX+(i+.5)*MP-x)**2+(MX+(j+.5)*MP-z)**2)/(R*R);if(d>=1)continue;const k=i+j*MN,v=max(-HC[k],h*(1-d)*(1-d));HC[k]+=v;HS[k]+=v}
    const c=cel4(x,z);if(!this.pas[c]){this.pas[c]=1;this.neuf.push(c)}}
  // Un cadavre s'en va. enterre : il devient de la terre, et la surface ne bouge pas
  retirer(c,enterre=false){
    if(!this.v[c])return;this.v[c]=0;this.vivants--;const x=this.x[c],z=this.z[c],l=this.cases.get(this.cle(x,z));if(l){const i=l.indexOf(c);if(i>=0)l.splice(i,1)}
    const h=this.h[c],R=this.r[c];if(h>0){this.bosse(x,z,R,-h);if(enterre)G_TERRAIN.modeler(x,z,R,(k,X,Z,y)=>{const d=((X-x)**2+(Z-z)**2)/(R*R);if(d>=1)return y;const f=(1-d)*(1-d);SOLD[k*4+1]=min(255,SOLD[k*4+1]+150*f);return y+h*f});else this.tasser(x,z)}this.h[c]=0}
  // Ce qui reposait sur elle redescend
  tasser(x,z){for(let b=-1;b<=1;b++)for(let a=-1;a<=1;a++){const l=this.cases.get(this.cle(x+a*2,z+b*2));if(l)for(const c of l){const g=lireG(HS,this.x[c],this.z[c])-this.h[c]*.8;if(this.b0[c]>g+.18)this.poserA(c,g)}}}
  poserA(c,base){const u=doux(min(1,this.t[c]*3.4)),y=mix(this.y0[c],this.y[c],u);this.y0[c]=y;this.b0[c]=base;this.y[c]=base+this.of[c];if(this.t[c]>.29){this.t[c]=0;for(let k=0;k<4;k++)this.q0[c*4+k]=this.q[c*4+k]}}
  poser(i){
    const e=fEsp[i],s=fEch[i];let x=fX[i],z=fZ[i];const c=this.k;this.k=(this.k+1)%NCA;if(this.v[c])this.retirer(c,this.surTerre(this.x[c],this.z[c]));this.n=max(this.n,c+1);
    // Une morte au sommet d'un tas roule vers le bas : le tas s'etale en talus au lieu de monter en colonne
    if(dedans(x,z)&&abs(x)<250&&abs(z)<250)for(let q=0;q<5;q++){const h0=lireG(HS,x,z);let b=h0-.62*s,bx=0,bz=0;for(let k=0;k<8;k++){const a=k*PI/4+fSem[i]*6,X=x+cos(a)*1.25,Z=z+sin(a)*1.25,h=lireG(HS,X,Z);if(h<b){b=h;bx=X;bz=Z}}if(!bx)break;x=mix(x,bx,.85);z=mix(z,bz,.85)}
    this.v[c]=1;this.vivants++;this.x[c]=x;this.z[c]=z;this.s[c]=s;this.e[c]=e;this.m[c]=fMas[i];this.g[c]=fSem[i];this.b[c]=fBru[i];this.bl[c]=.55+.44*random();this.t[c]=0;for(let k=0;k<4;k++)this.q0[c*4+k]=fQ[i*4+k];
    // Couchee sur le dos, sur le flanc ou affaissee ; posee contre la pente
    const r=random(),ro=r<.62?PI+autour0(.35):r<.90?(random()<.5?1:-1)*hasard(1.25,1.75):autour0(.25),n=normaleDe(HS,x,z,T1,1.1);QA.setFromUnitVectors(HAUT,n);QB.setFromAxisAngle(HAUT,random()*TAU);QC.setFromAxisAngle(AXZ,ro);QA.multiply(QB).multiply(QC);this.q[c*4]=QA.x;this.q[c*4+1]=QA.y;this.q[c*4+2]=QA.z;this.q[c*4+3]=QA.w;
    let base=praticable(x,z);if(dedans(x,z)){let m=base;const q=(e===1?1.5:.8)*s;for(const [u,w] of [[q,0],[-q,0],[0,q],[0,-q]])m+=lireG(HS,x+u,z+w);base=min(base,m/5+.25)}const co=cos(ro),of=(co<0?.42+(-co)*(DOS[e]-.42):.42*(1-co)-.60*co)*s*.93-.06;this.y0[c]=fY[i];this.of[c]=of;this.b0[c]=base;this.y[c]=base+of;
    const haut_=dedans(x,z)?HS[icm(x,z)]-H0[icm(x,z)]:9;this.r[c]=(e===1?2.3:1.35)*s;this.h[c]=(e===1?1.05:.50)*s*rampe(haut_,6.2,4.4);if(this.h[c]>0)this.bosse(x,z,this.r[c],this.h[c]);
    const k=this.cle(x,z);let l=this.cases.get(k);if(!l)this.cases.set(k,l=[]);l.push(c);
    // Les plus profondes deviennent de la terre, sans que rien ne bouge en surface
    if(l.length>6){const sf=lireG(HS,x,z);for(let q=0;q<l.length-5;q++){const d=l[q];if(this.t[d]>3&&(this.y[d]<sf-1.1*this.s[d]||l.length>10)){this.retirer(d,this.surTerre(this.x[d],this.z[d]));break}}}
  }
  // Sur un toit ou un mur, une morte ne devient pas de la terre
  surTerre(x,z){if(!dedans(x,z))return false;const k=icm(x,z);return HS[k]-HC[k]<H[k]+.3}
  // Ce qui les portait s'est effondre : elles tombent avec
  tomber(x0,x1,z0,z1){for(let b=floor((z0+256)*.5);b<=floor((z1+256)*.5);b++)for(let a=floor((x0+256)*.5);a<=floor((x1+256)*.5);a++){const l=this.cases.get(a+b*256);if(!l)continue;for(const c of l){const g=praticable(this.x[c],this.z[c])-this.h[c]*.8;if(this.b0[c]>g+.5)this.poserA(c,g)}}}
  // Un tas change les chemins : une rampe de mortes contre un mur devient un passage
  chemins(dt){this.tc=(this.tc||0)-dt;if(this.tc>0||!this.neuf.length)return;this.tc=.7;for(const c of this.neuf.splice(0,40)){this.pas[c]=0;const i=c%CN4,j=c/CN4|0;passages(i-1,i+1,j-1,j+1)}}
  // Le Rempart ecrase ce qu'il pietine : la carcasse eclate, la vue reste degagee. Sur le beton, les vieilles carcasses glissent et disparaissent
  pietiner(dt,J){let k=0;const x=J.p.x,z=J.p.z,y=J.p.y;for(let b=-1;b<=1;b++)for(let a=-1;a<=1;a++){const l=this.cases.get(this.cle(x+a*2,z+b*2));if(!l)continue;for(let i=l.length-1;i>=0&&k<3;i--){const c=l[i],d=hypot(this.x[c]-x,this.z[c]-z);if(d<1.35*this.s[c]&&abs(this.y[c]-y)<2.4&&this.t[c]>.35&&this.e[c]!==1){k++;const X=this.x[c],Z=this.z[c],Y=this.y[c];G_FX.sucs(X,Y+.4,Z,(X-x)*.4,.5,(Z-z)*.4,.8,1);G_MORCEAUX.deCadavre(c,X-x,Z-z);G_TERRAIN.marques.poser(X,Z,hasard(1.4,2.2),0,.9);G_SON?.a('craque',X,Y,Z,.6);this.retirer(c)}}}
    this.chemins(dt)}
  // Une explosion remet les morts en l'air
  souffler(x,z,R,f=1){let k=0;const pro=[];for(let b=floor((z-R+256)*.5);b<=floor((z+R+256)*.5);b++)for(let a=floor((x-R+256)*.5);a<=floor((x+R+256)*.5);a++){const l=this.cases.get(a+b*256);if(l)pro.push(...l)}for(const i of pro){if(k>=34)break;if(!this.v[i])continue;const dx=this.x[i]-x,dz=this.z[i]-z,d=hypot(dx,dz);if(d>R)continue;if(random()<.3&&d>R*.5)continue;const G=G_ESSAIM;let j=G.libres.pop();if(j===undefined){if(G.n>=FM)break;j=G.n++}k++;const e=this.e[i],l=d||1,w=(1-d/R*.6)*f*(e===1?.35:1);fEsp[j]=e;fEt[j]=3;fX[j]=this.x[i];fY[j]=max(this.y[i],praticable(this.x[i],this.z[i])+.4);fZ[j]=this.z[i];fEch[j]=this.s[i];fSem[j]=this.g[i];fMas[j]=this.m[i]|(random()<.5?1<<floor(random()*6):0);fBru[j]=min(1,this.b[i]+(d<R*.6?.6:.15));fPV[j]=0;fPM[j]=1;fT[j]=.8;fAm[j]=0;fMand[j]=0;fCourb[j]=0;fTet[j]=0;fGen[j]++;fMode[j]=0;fVX[j]=dx/l*w*hasard(5,15);fVZ[j]=dz/l*w*hasard(5,15);fVY[j]=w*hasard(6,15);for(let q=0;q<4;q++)fQ[j*4+q]=this.q[i*4+q];fNX[j]=autour0(1);fNY[j]=autour0(.4);fNZ[j]=autour0(1);fSon[j]=hasard(3,8);this.retirer(i)}return k}
  bruler(x,z,R,dt){for(let b=-ceil(R/2);b<=ceil(R/2);b++)for(let a=-ceil(R/2);a<=ceil(R/2);a++){const l=this.cases.get(this.cle(x+a*2,z+b*2));if(l)for(const c of l)if(hypot(this.x[c]-x,this.z[c]-z)<R){this.b[c]=min(1,this.b[c]+dt*.8);if(this.b[c]>.97&&random()<dt*.05&&this.h[c]>.1){this.bosse(this.x[c],this.z[c],this.r[c],-.05);this.h[c]-=.05}}}}
  dessiner(cam,fr){
    const L=G_ESSAIM.lots,O=G_ESSAIM.lo,cx=cam.position.x,cy=cam.position.y,cz=cam.position.z,b=G_ESSAIM.bo,zo=tan(cam.fov*PI/360)/.65;
    for(let i=0;i<this.n;i++){if(!this.v[i])continue;const e=this.e[i],E=ESP[e],s=this.s[i],x=this.x[i],z=this.z[i];if(this.t[i]<9)this.t[i]+=dtG;const u=doux(this.t[i]*3.4),y=mix(this.y0[i],this.y[i],u),d=hypot(x-cx,y-cy,z-cz);b.center.set(x,y,z);b.radius=E.lg*1.5*s;const vu=fr.intersectsSphere(b);if(!vu&&d>34)continue;
      let qx=this.q[i*4],qy=this.q[i*4+1],qz=this.q[i*4+2],qw=this.q[i*4+3];if(u<1){QA.set(this.q0[i*4],this.q0[i*4+1],this.q0[i*4+2],this.q0[i*4+3]);QA.slerp(QB.set(qx,qy,qz,qw),u);qx=QA.x;qy=QA.y;qz=QA.z;qw=QA.w}
      const pose=t=>{if(t.k>=t.places)return false;const o=t.k++*20,a=t.t;a[o]=x;a[o+1]=y;a[o+2]=z;a[o+3]=s;a[o+4]=qx;a[o+5]=qy;a[o+6]=qz;a[o+7]=qw;a[o+8]=this.g[i];a[o+9]=0;a[o+10]=1;a[o+11]=0;a[o+12]=.35;a[o+13]=.15*(this.g[i]-.5);a[o+14]=1;a[o+15]=.2;a[o+16]=this.m[i];a[o+17]=floor(this.bl[i]*14)+this.g[i]*.98;a[o+18]=this.b[i];a[o+19]=max(0,1-this.t[i]*.22);return true};
      if(vu){const g=d*zo/(E.lg*.53*s)*.72*max(1,G_ESSAIM.qF[e]);let l=g<8?1:g<30?2:g<95?3:4;while(l<5&&!pose(L[e][l]))l++}if(d<48)pose(O[e][0]);if(d<110)pose(O[e][1])}
  }
}
// Morceaux qui volent puis restent : pattes, tetes, abdomens, antennes. Meme modele que la fourmi, un seul morceau visible
const NMO=1400;
class Morceaux{
  constructor(){const f=()=>new Float32Array(NMO);for(const k of ['x','y','z','vx','vy','vz','wx','wy','wz','s','g','b','t'])this[k]=f();this.q=new Float32Array(NMO*4);this.e=new Uint8Array(NMO);this.p=new Uint8Array(NMO);this.a=new Uint8Array(NMO);this.k=0;this.n=0}
  vider(){this.a.fill(0);this.k=0;this.n=0}
  os(p){return p<6?10+p*4+1:p===6?1:p===7?9:p<10?p-4:p-8}
  ant(i,p,o={}){
    const e=fEsp[i],m=M[ESP[e].n];if(!m)return;const c=this.k;this.k=(this.k+1)%NMO;this.n=max(this.n,c+1);const s=fEch[i];if(fEt[i]===3)for(let k=0;k<4;k++)this.q[c*4+k]=fQ[i*4+k];else G_ESSAIM.orienter(i,this.q,c*4);QA.set(this.q[c*4],this.q[c*4+1],this.q[c*4+2],this.q[c*4+3]);const J=T1.copy(m.os.p[this.os(p)]).multiplyScalar(s).applyQuaternion(QA);
    this.x[c]=fX[i]+J.x;this.y[c]=fY[i]+J.y;this.z[c]=fZ[i]+J.z;this.s[c]=s;this.g[c]=fSem[i];this.b[c]=fBru[i];this.e[c]=e;this.p[c]=p;this.a[c]=2;this.t[c]=0;const f=min(22,(o.pousse||6)*.7),w=hypot(J.x,J.z)||1;
    this.vx[c]=(o.dx||0)*f*hasard(.3,1.2)+J.x/w*hasard(1,6)+autour0(3);this.vz[c]=(o.dz||0)*f*hasard(.3,1.2)+J.z/w*hasard(1,6)+autour0(3);this.vy[c]=hasard(3,11)+(o.haut||0)*.4;this.wx[c]=autour0(11);this.wy[c]=autour0(11);this.wz[c]=autour0(11);
    G_FX.p(GOUTTE,this.x[c],this.y[c],this.z[c],this.vx[c]*.6,this.vy[c]*.7,this.vz[c]*.6,hasard(.5,1),hasard(.05,.12),.02,.30,.33,.045,1,.3,20,.03);
  }
  deCadavre(c,dx,dz){const C=G_CADAVRES,e=C.e[c],m=M[ESP[e].n],l=hypot(dx,dz)||1;let n=0;for(const p of [7,6,0,1,2,3,4,5]){if(C.m[c]>>p&1||n>3||random()<.45)continue;n++;const i=this.k;this.k=(this.k+1)%NMO;this.n=max(this.n,i+1);for(let k=0;k<4;k++)this.q[i*4+k]=C.q[c*4+k];QA.set(C.q[c*4],C.q[c*4+1],C.q[c*4+2],C.q[c*4+3]);const J=T1.copy(m.os.p[this.os(p)]).multiplyScalar(C.s[c]).applyQuaternion(QA);this.x[i]=C.x[c]+J.x;this.y[i]=C.y[c]+J.y+.2;this.z[i]=C.z[c]+J.z;this.s[i]=C.s[c];this.g[i]=C.g[c];this.b[i]=C.b[c];this.e[i]=e;this.p[i]=p;this.a[i]=2;this.t[i]=0;this.vx[i]=dx/l*hasard(2,6)+autour0(2);this.vz[i]=dz/l*hasard(2,6)+autour0(2);this.vy[i]=hasard(2,5);this.wx[i]=autour0(8);this.wy[i]=autour0(8);this.wz[i]=autour0(8)}}
  maj(dt){for(let i=0;i<this.n;i++){if(this.a[i]!==2)continue;this.t[i]+=dt;this.vy[i]-=22*dt;const x=this.x[i]+=this.vx[i]*dt,z=this.z[i]+=this.vz[i]*dt;this.y[i]+=this.vy[i]*dt;const o=i*4,w=QA.set(this.q[o],this.q[o+1],this.q[o+2],this.q[o+3]);QB.set(this.wx[i]*dt*.5,this.wy[i]*dt*.5,this.wz[i]*dt*.5,1).normalize();w.premultiply(QB);this.q[o]=w.x;this.q[o+1]=w.y;this.q[o+2]=w.z;this.q[o+3]=w.w;if(random()<dt*14)G_FX.p(GOUTTE,x,this.y[i],z,autour0(1),0,autour0(1),.5,.05,.02,.28,.31,.04,1,.3,20,.03);
      const g=praticable(x,z)+.10*this.s[i];if(this.y[i]<g){this.y[i]=g;if(this.vy[i]<-3.5){this.vy[i]*=-.32;this.vx[i]*=.55;this.vz[i]*=.55;this.wx[i]*=.6;this.wy[i]*=.6;this.wz[i]*=.6;G_TERRAIN.marques.poser(x,z,hasard(.3,.8),0,.75);if(random()<.4)G_SON?.a('gicle',x,g,z,.4)}else this.a[i]=1}}}
  dessiner(cam,fr){
    const L=G_ESSAIM.lots,O=G_ESSAIM.lo,b=G_ESSAIM.bo,c=cam.position;for(let i=0;i<this.n;i++){if(!this.a[i])continue;const x=this.x[i],y=this.y[i],z=this.z[i],d=hypot(x-c.x,y-c.y,z-c.z);if(d>110)continue;b.center.set(x,y,z);b.radius=2*this.s[i];if(!fr.intersectsSphere(b))continue;const e=this.e[i],p=this.p[i],s=this.s[i],o=i*4;QA.set(this.q[o],this.q[o+1],this.q[o+2],this.q[o+3]);const J=T1.copy(M[ESP[e].n].os.p[this.os(p)]).multiplyScalar(s).applyQuaternion(QA),ma=8191&~(1<<p)&~(p===6?3840:0);
      const pose=t=>{if(t.k>=t.places)return false;const o=t.k++*20,a=t.t;a[o]=x-J.x;a[o+1]=y-J.y;a[o+2]=z-J.z;a[o+3]=s;a[o+4]=QA.x;a[o+5]=QA.y;a[o+6]=QA.z;a[o+7]=QA.w;a[o+8]=this.g[i];a[o+9]=0;a[o+10]=1;a[o+11]=0;a[o+12]=.5;a[o+13]=0;a[o+14]=p<6?.45:0;a[o+15]=0;a[o+16]=ma;a[o+17]=10+this.g[i]*.98;a[o+18]=this.b[i];a[o+19]=.3;return true};
      let l=d<13?1:d<48?2:3;while(l<5&&!pose(L[e][l]))l++;if(d<40)pose(O[e][0])}
  }
}

// ===== 66-pontes.js
// La ponte : treize oeufs pris dans la resine. Chacun a sa resistance et creve pour son compte ; passe le delai, ceux qui restent eclosent.
// Une vraie cible pour toutes les armes, comme un colosse. Le modele est une piece du fort : morceaux 0 a 12 les oeufs, 13 la resine, qui garde leur empreinte.
const AMBRE=[.55,.24,.035];
class Ponte{
  constructor(k){this.k=k;this.nid=1;this.nom='Œufs';this.vif=false;this.e=null;this.no=0;this.choc=new Float32Array(24);this.dx=new Float32Array(24);this.dz=new Float32Array(24);this.tc=new Float32Array(24);this.g=new Float32Array(24)}
  // La piece et ses lots, si le fort ne les connait pas. Un oeuf qui palpite se dessine seul, gonfle et penche sur son pied
  static preparer(scene,ombres){
    if(!M.ponte||!G_FORT)return;KIT.ponte??={pvc:46,ennemi:1,terre:1,seul:1};const L=G_FORT.lots.ponte??=[0,1,2,3].filter(l=>l<M.ponte.lods.length).map(l=>new LotPiece(scene,ombres,'ponte',l,16,{casc:l<2?3:2}));
    L.forEach((lot,l)=>{if(lot.palpite)return;lot.palpite=1;const f=LotPiece.prototype.ajoute;lot.ajoute=function(x,y,z,e,qx,qy,qz,qw,ma,dg,gr,seul=-1,cx=0,cy=0,cz=0,lu=1){
      if(seul<0&&l<3)for(const N of PONTES)if(N.e&&N.vif&&N.e.x===x&&N.e.z===z&&N.anime){N.dessiner(lot,f,y);return}f.call(lot,x,y,z,e,qx,qy,qz,qw,ma,dg,gr,seul,cx,cy,cz,lu)}})}
  poser(x,z,cap,force){
    if(M.ponte&&!G_FORT.lots.ponte)Ponte.preparer(G_R.scene,G_OMBRES);const e=G_FORT.el(M.ponte?'ponte':'nid',x,0,z,cap,sol(x,z)-.04);if(!e)return null;this.no=e.m.oeufs||e.n;const p=64*force*(1+.10*max(0,(G_P?.g||0)-6));let s=0;
    // Un gros oeuf encaisse un peu mieux qu'un petit : trois a cinq balles de pistolet la premiere fois
    for(let q=0;q<e.n;q++){const c=e.C[q],k=q<this.no?lim(.55+.32*(c.h||1.6),.8,1.25)*hasard(.95,1.05):99;e.pv[q]=e.pv0[q]=p*k;if(q<this.no)s+=p*k;this.choc[q]=this.dx[q]=this.dz[q]=0;this.tc[q]=-1;this.g[q]=random()*TAU}
    Object.assign(this,{vif:true,mort:0,t:0,tE:1e9,ech:0,e,x,z,y:sol(x,z),pvm:s,touche:0,c:-1,par:undefined,anime:0,nait:9,force:0});/* Pondue sous nos yeux, elle gonfle ; posee d'avance, elle est deja la */if(G_P?.phase==='vague'&&G_CERVEAU?.t>1.5){this.nait=0;this.anime=1}G_FORT.sale(x,z,5);return this}
  get reste(){const e=this.e;if(!e)return 0;let n=0,m=e.masque&(2**this.no-1);while(m){n+=m&1;m>>=1}return n}
  get pv(){const e=this.e;if(!e)return 0;let s=0;for(let q=0;q<this.no;q++)if(e.dans(q))s+=max(0,e.pv[q]);return s}
  // On vise le plus gros oeuf encore debout
  centre(o){const e=this.e;let m=-1,b=0;if(e)for(let k=0;k<this.no;k++)if(e.dans(k)){const q=e.C[k].b,v=q[0]*q[1]*q[2];if(v>b){b=v;m=k}}return m<0?o.set(this.x,this.y+1,this.z):e.monde(e.C[m].c,o)}
  ligne(a,d,L,ep=0){const e=this.e;if(!this.vif||!e?.vif)return -1;const X=a.x-e.x,Z=a.z-e.z,Y=a.y-e.y,lx=X*e.c-Z*e.s,lz=X*e.s+Z*e.c,dx=d.x*e.c-d.z*e.s,dz=d.x*e.s+d.z*e.c;{const p=-(X*d.x+(Y-e.h/2)*d.y+Z*d.z),q=X*X+(Y-e.h/2)**2+Z*Z-p*p,R=hypot(e.R,e.h/2)+ep;if(q>R*R||p<-R)return -1}
    let b=L+.45,c=-1;for(let k=0;k<this.no;k++){if(!e.dans(k))continue;const C=e.C[k];let t0=0,t1=b,ok=1;for(let j=0;j<3&&ok;j++){const o=j===0?lx:j===1?Y:lz,v=j===0?dx:j===1?d.y:dz,m=C.c[j],h=C.b[j]+ep;if(abs(v)<1e-7){if(abs(o-m)>h)ok=0;continue}let p=(m-h-o)/v,q=(m+h-o)/v;if(p>q){const w=p;p=q;q=w}if(p>t0)t0=p;if(q<t1)t1=q;if(t0>t1)ok=0}if(ok&&t0<b){b=t0;c=k}}
    if(c<0)return -1;this.c=c;return max(0,b-.12)}
  blesser(D,o={}){
    const e=this.e;if(!this.vif||!e?.vif||G_P.phase==='camp')return 0;let c=this.c;if(c<0||c>=this.no||!e.dans(c)){c=-1;for(let k=0;k<this.no;k++)if(e.dans(k)&&(c<0||e.pv[k]<e.pv[c]))c=k}if(c<0)return 0;
    this.touche=1;this.par=o.par;e.pv[c]-=D*(o.par==='tour'?.4:1);this.choc[c]=1;this.dx[c]=o.dx||autour0(.6);this.dz[c]=o.dz||autour0(.6);
    if(e.pv[c]<=0)this.crever(c,o.dx||0,o.dz||0);else if(random()<.6){const w=e.monde(e.C[c].c,T3),r=e.C[c].b[0]*.9,dx=-(o.dx||0),dz=-(o.dz||0);for(let i=0;i<5;i++)G_FX.p(GOUTTE,w.x+dx*r,w.y+autour0(.3),w.z+dz*r,dx*hasard(1,5)+autour0(1.4),hasard(.5,4),dz*hasard(1,5)+autour0(1.4),hasard(.5,1.1),hasard(.03,.09),.03,...AMBRE,1,.35,20,.03);if(random()<.5)G_SON?.a('impact_chair',w.x,w.y,w.z,.6)}
    if(!o.par)G_HUD?.geant(this);return 0}
  zone(x,y,z,R,D,o={}){const e=this.e;if(!this.vif||!e?.vif||hypot(x-this.x,z-this.z)>R+e.R||y>this.y+e.h+R)return 0;const p={...o,dx:0,dz:0};for(let k=0;k<this.no&&this.vif;k++){if(!e.dans(k))continue;const c=e.C[k],w=e.monde(c.c,T4),X=w.x-x,Z=w.z-z,l=hypot(X,Z)||1,d=max(0,hypot(X,w.y-y,Z)-(c.b[0]+c.b[1]+c.b[2])/3);if(d>R)continue;this.c=k;p.dx=X/l*.7;p.dz=Z/l*.7;this.blesser(D*(1-.55*d/R),p)}return 0}
  // La peau cede d'un coup : le suc part du cote ou la balle sort, les lambeaux retombent, les voisins tremblent
  crever(k,dx,dz,eclos=0){
    const e=this.e;if(!e.dans(k))return;e.masque&=~(1<<k);e.vif--;const c=e.C[k],w=e.monde(c.c,T3),x=w.x,y=w.y,z=w.z,r=c.b[0],h=c.b[1];G_FORT.sale(e.x,e.z,e.R+.4);
    G_FX.sucs(x,y,z,dx*.8,.5+eclos*.5,dz*.8,1.2+r,1.1+r);
    for(let i=0;i<16;i++){const a=random()*TAU,v=hasard(1.5,6);G_FX.p(GOUTTE,x+cos(a)*r*.7,y+autour0(h*.7),z+sin(a)*r*.7,cos(a)*v+dx*4,hasard(1,7),sin(a)*v+dz*4,hasard(.7,1.6),hasard(.05,.15),.03,...AMBRE,1,.3,21,.03)}
    for(let i=0;i<7;i++){const a=random()*TAU,v=hasard(1,5);G_FX.p(DEBRIS,x+cos(a)*r*.8,y+autour0(h*.6),z+sin(a)*r*.8,cos(a)*v+dx*3,hasard(2,7),sin(a)*v+dz*3,hasard(1.2,2.4),hasard(.10,.26)*(.6+r),.08,.42,.20,.05,1,.5,17,0,1)}
    for(let i=0;i<4;i++)G_FX.p(FUMEE,x,y+autour0(.4),z,autour0(1.4)+dx,hasard(.4,1.8),autour0(1.4)+dz,hasard(.7,1.5),.4*r+.2,1.5*r+.9,.44,.26,.08,.38,1.8);
    G_SON?.a('eclate',x,y,z,.9+.4*r,hasard(.82,1.05)-.15*r);G_TERRAIN.marques.poser(x,z,r*2.1,.1,1);
    for(let q=0;q<this.no;q++)if(q!==k&&e.dans(q)){const C=e.C[q].c,X=C[0]-c.c[0],Z=C[2]-c.c[2],l=hypot(X,Z)||1;if(l<1.9&&this.choc[q]<.6){this.choc[q]=.6;this.dx[q]=X/l*e.c+Z/l*e.s;this.dz[q]=-X/l*e.s+Z/l*e.c}}
    if(eclos)this.eclore?.(x,y,z);if(this.reste<=0){this.vif=false;this.anime=0}}
  maj(dt){
    if(!this.vif||!enBataille())return;const e=this.e,c=G_R.cam.position,d=hypot(this.x-c.x,this.z-c.z);this.t+=dt;this.nait+=dt;const u=this.t/this.tE,p=this.force=lim((u-.6)/.4,0,1);let agit=this.nait<1.8||p>0;
    for(let k=0;k<this.no;k++)if(this.choc[k]>.01){this.choc[k]*=exp(-dt*3.4);agit=true}this.anime=agit&&d<150?1:0;
    // Ils suintent : des gouttes le long de la peau, de plus en plus
    if(p>0&&d<80&&random()<dt*(3+26*p)){const k=floor(random()*this.no);if(e.dans(k)){const C=e.C[k],a=random()*TAU,s=hasard(-.2,.75),r=sqrt(1-s*s)*C.b[0]*1.12;T3.set(C.c[0]+cos(a)*r,C.c[1]+s*C.b[1],C.c[2]+sin(a)*r);const x=e.x+T3.x*e.c+T3.z*e.s,z=e.z-T3.x*e.s+T3.z*e.c;G_FX.p(GOUTTE,x,e.y+T3.y,z,autour0(.25),-.1,autour0(.25),hasard(.8,1.5),hasard(.03,.07),.05,...AMBRE,1,1.5,3.4,.05);if(p>.5&&random()<.25)G_FX.p(FUMEE,x,e.y+T3.y,z,autour0(.3),hasard(.3,.9),autour0(.3),hasard(1.2,2.4),.12,.9,.50,.36,.18,.16,1)}}
    if(this.t<=this.tE)return;if(!this.ech){this.ech=1;let f=-1;for(let k=0;k<this.no;k++)if(e.dans(k)){this.tc[k]=f<0?0:hasard(.1,1.7);f=k}}
    for(let k=0;k<this.no;k++)if(e.dans(k)&&(this.tc[k]-=dt)<=0){this.crever(k,0,0,1);if(!this.vif)return}}
  // Un oeuf a la fois : il bat, il gonfle, il bascule sur son pied quand on le touche
  dessiner(lot,ajoute,y){
    const e=this.e,T_=U.temps.value,p=this.force,dy=y-e.y,m=e.masque&~(2**this.no-1);if(m)ajoute.call(lot,e.x,y,e.z,1,e.q.x,e.q.y,e.q.z,e.q.w,m,0,e.sem,-1,0,0,0,1);
    for(let k=0;k<this.no;k++){if(!e.dans(k))continue;const P=e.C[k].pied||e.C[k].c,g=this.g[k],w=T_*(1.1+3.6*p*p)*TAU*.62+g,b=pow(max(0,sin(w)),4)+.55*pow(max(0,sin(w-1.05)),4),c=this.choc[k],n=this.nait<1.8?mix(.35,1,doux((this.nait-k*.05)/1.1)):1,fin=rampe(this.t,this.tE-9,this.tE),s=n*(1+(.010+.062*p)*b+c*.05*sin(T_*31+g)),
        o=c*.16*cos(T_*19),r=(.012*p+.055*fin)*sin(T_*(7+11*fin)+g*3);e.monde(P,T5);
      QB.set((this.dz[k]*o+r)*.5,0,(-this.dx[k]*o+r*cos(T_*5.3+g))*.5,1).normalize().multiply(e.q);ajoute.call(lot,T5.x,T5.y+dy,T5.z,s,QB.x,QB.y,QB.z,QB.w,16777215,0,e.sem,k,P[0],P[1],P[2],1+(.5+1.6*fin)*p*b)}}
}
const PONTES=Array.from({length:8},(_,k)=>new Ponte(k));

// ===== 68-geants.js
// Les deux geants : le Fourmilion, qui chasse sous terre, et la Reine, forteresse qui marche.
const RV1=new V3(),RV2=new V3(),raySph=(a,d,x,y,z,r)=>{const ox=x-a.x,oy=y-a.y,oz=z-a.z,p=ox*d.x+oy*d.y+oz*d.z,q=ox*ox+oy*oy+oz*oz-p*p;return p<0||q>r*r?-1:p-sqrt(r*r-q)};
class Fourmilion{
  constructor(scene,ombres){this.vif=false;this.nom='Fourmilion';this.pose=new Pose('fourmilion');this.lots=[0,1].map(l=>new LotActeur(scene,ombres,'fourmilion',l,1,'bete'));this.p=new V3()}
  naitre(x,z){if(this.vif)return;Object.assign(this,{vif:true,et:'nage',t:0,pv:3800*G_ESSAIM.force,e:0,out:0,cap:0,bl:0,mach:0,mordT:0,vx:0,vz:0,n:0});this.pvm=this.pv;this.p.set(x,sol(x,z),z);G_SON?.a('fourmilion_cri',x,Y0,z,1.2);G_CERVEAU?.radio('fourmilion')}
  centre(o){return o.set(this.p.x,this.p.y+(this.et==='ouvert'?.6:-3),this.p.z)}
  ligne(a,d,L,ep){if(this.et!=='ouvert')return -1;const t=raySph(a,d,this.p.x,this.p.y+.2+this.out*.8,this.p.z,2.3+ep);return t>=0&&t<L?t:-1}
  zone(x,y,z,R,D,o){if(this.et!=='ouvert')return 0;const d=hypot(x-this.p.x,max(0,abs(y-this.p.y-1)-1.2),z-this.p.z);return d<R+2?this.blesser(D*(o.fort?1:1.2),o):0}
  blesser(d,o={}){if(this.et!=='ouvert')return 0;this.pv-=d;this.bl=1-this.pv/this.pvm;const p=this.p;if(random()<.5)G_FX.sucs(p.x+autour0(1),p.y+1.4,p.z+autour0(1),0,1,0,.7,1.4);if(this.pv<=0){this.mourir();return 1}return 0}
  mourir(){this.et='mort';this.vif=false;this.t=0;const p=this.p;G_SON?.a('fourmilion_cri',p.x,p.y,p.z,1.6);for(let i=0;i<5;i++)apres(i*.17+.01,()=>{G_FX.sucs(p.x+autour0(2),p.y+1.5,p.z+autour0(2),autour0(.4),1.2,autour0(.4),3,2.6);G_SON?.a('eclate',p.x,p.y,p.z,1.4)});G_TERRAIN.marques.poser(p.x,p.z,8,.2,1);G_FX.sec=max(G_FX.sec,.8);G_P?.bonus(40,'Fourmilion abattu');G_TEMPS.ralentir(.4,.3)}
  maj(dt,J){
    if(!this.vif){if(this.et==='mort'){this.t+=dt;this.out=max(-.6,this.out-dt*.35)}return}
    this.t+=dt;const p=this.p,dx=J.p.x-p.x,dz=J.p.z-p.z,d=hypot(dx,dz)||1;this.e-=dt;
    if(this.et==='nage'){ // Un bourrelet file sous la surface
      const v=min(12,5+this.t*1.6);this.vx+=(dx/d*v-this.vx)*vers(1.7,dt);this.vz+=(dz/d*v-this.vz)*vers(1.7,dt);p.x+=this.vx*dt;p.z+=this.vz*dt;p.y=sol(p.x,p.z);G_SISMIQUE=max(G_SISMIQUE,.9/(1+d*.05));G_SON?.boucle('tremblement',1.1/(1+d*.04));
      if(this.e<0){this.e=.09;G_TERRAIN.bourrelet(p.x,p.z,2.6,1.25);G_FX.poussiere(p.x,p.y+.6,p.z,3.4,5,1.6);for(let i=0;i<4;i++)G_FX.p(DEBRIS,p.x+autour0(1.6),p.y+.9,p.z+autour0(1.6),this.vx*.3+autour0(3),hasard(3,8),this.vz*.3+autour0(3),1,hasard(.08,.28),.05,.16,.13,.10,1,.1,21,0,1);G_FORT.zone(p.x,p.y+.5,p.z,2.2,16)}
      G_ESSAIM.autour(p.x,p.z,2.6,i=>{if(fSon[i]<=0&&ESP[fEsp[i]].masse<8){fEt[i]=2;fMode[i]=0;fVY[i]=hasard(5,9);fSon[i]=.8;fT[i]=0}});if(this.t>1.2&&(d<3.4||this.t>15)){this.et='ouvre';this.t=0;G_SON?.a('jaillit',p.x,p.y,p.z,1.6);G_SON?.a('fourmilion_cri',p.x,p.y,p.z,1.3)}}
    else if(this.et==='ouvre'||this.et==='ouvert'){const R=10.5,u=this.et==='ouvre'?min(1,this.t/1.5):1,y0=this.y0??=p.y;this.out+=((this.et==='ouvert'?1:u*.4)-this.out)*vers(4,dt);p.y=y0-3.2*u;G_SISMIQUE=max(G_SISMIQUE,.7/(1+d*.06));G_SON?.boucle('sable',1.2/(1+d*.05));
      if(this.e<0&&this.et==='ouvre'){this.e=.07;G_TERRAIN.modeler(p.x,p.z,R*1.25,(k,X,Z,h)=>{const q=hypot(X-p.x,Z-p.z)/R*(1+.06*gn(X*.8,Z*.8));if(q>1.25)return h;SOLD[k*4]=max(SOLD[k*4],255*(1-rampe(q,.9,1.25)));SOLD[k*4+1]*=.6;const c=q<1?y0-3.4*u*(1-q)**.9:y0+.5*u*exp(-(((q-1.05)/.13)**2));return q<1?min(h,c):max(h,min(c,h+.12))});G_FORT.zone(p.x,y0,p.z,R*.55,30);G_FORT.sale(p.x,p.z,R)}
      // Le sable coule vers la gueule, et emporte tout
      for(let i=0;i<3;i++){const a=random()*TAU,r=hasard(3,R);G_FX.p(FUMEE,p.x+cos(a)*r,sol(p.x+cos(a)*r,p.z+sin(a)*r)+.2,p.z+sin(a)*r,-cos(a)*5,.2,-sin(a)*5,hasard(.5,1),.3,1.0,.36,.31,.24,.22,.6,1,0,1)}if(random()<dt*18){const a=random()*TAU,r=hasard(4,R);G_FX.p(DEBRIS,p.x+cos(a)*r,sol(p.x+cos(a)*r,p.z+sin(a)*r)+.2,p.z+sin(a)*r,-cos(a)*7,1,-sin(a)*7,1,hasard(.08,.25),.06,.18,.15,.11,1,.1,14,0,1)}
      if(d<R*1.08&&J.sol&&!J.mort&&!J.saisi){const f=(7.5+9*(1-d/R))*u;J.v.x-=(J.p.x-p.x)/d*f*dt*5.2;J.v.z-=(J.p.z-p.z)/d*f*dt*5.2}
      G_ESSAIM.autour(p.x,p.z,R*.9,i=>{if(ESP[fEsp[i]].masse<8){const a=p.x-fX[i],b=p.z-fZ[i],l=hypot(a,b)||1;fVX[i]+=a/l*20*dt;fVZ[i]+=b/l*20*dt;if(l<2.2&&this.et==='ouvert'&&random()<dt*2)G_ESSAIM.blesser(i,1e4,{genre:'souffle',dx:autour0(1),dz:autour0(1),pousse:14,haut:9})}});
      this.mordT-=dt;this.mach=max(0,this.mach-dt*4);if(this.et==='ouvert'&&this.mordT<0&&d<5&&!J.mort){this.mordT=1.15;this.mach=1;G_SON?.a('fourmilion_machoires',p.x,p.y,p.z,1.4);if(d<2.9&&abs(J.p.y-p.y)<3.2){J.blesser(78*G_ESSAIM.degats,p.x,p.z,4);J.v.y=13;J.v.x=dx/d*7;J.v.z=dz/d*7;J.sol=false}}
      if(this.et==='ouvre'&&this.t>1.5){this.et='ouvert';this.t=0}else if(this.et==='ouvert'&&(this.t>9||this.t>4&&d>26)){this.et='rentre';this.t=0;G_SON?.a('fourmilion_cri',p.x,p.y,p.z,.8)}}
    else if(this.et==='rentre'){this.out-=dt*1.6;if(this.e<0){this.e=.1;const y0=this.y0,R=8;G_TERRAIN.modeler(p.x,p.z,R,(k,X,Z,h)=>{const q=hypot(X-p.x,Z-p.z)/R;return q<1&&h<y0-.9?h+.10*(1-q):h});G_FX.poussiere(p.x,sol(p.x,p.z),p.z,4,5)}if(this.t>2){this.et='nage';this.t=0;this.y0=undefined;this.vx=this.vz=0;p.y=sol(p.x,p.z);this.n++}}
    if(this.et==='nage')this.y0=undefined;
  }
  dessiner(){for(const l of this.lots)l.debut();if((this.vif&&this.et!=='nage')||this.et==='mort'&&this.out>-.55){const P=this.pose.repos(),t=U.temps.value,o=P.o.i,ou=.55+.12*sin(t*5)-.75*(this.mach>0?sin(PI*this.mach):0),m=this.et==='mort';P.tourne('tete',m?.4:.10*sin(t*2.3),m?0:.2*sin(t*1.1),.08*sin(t*1.7));if(o.mand_g!==undefined){P.tourne('mand_g',0,0,m?.1:-ou);P.tourne('mand_d',0,0,m?-.1:ou)}P.calcul().ecrire();const p=this.p,a=atan2(G_J.p.x-p.x,G_J.p.z-p.z);this.cap=m?this.cap:this.cap+angle(a-this.cap)*.06;this.lots[0].ajoute(p.x,p.y-4.2+4.2*max(0,this.out+.0),p.z,1,QA.setFromAxisAngle(HAUT,this.cap),P.ligne,this.bl,m?.3:0,0)}for(const l of this.lots)l.fin()}
}
// ---------- La Reine : trente-quatre metres de long, douze de haut. Elle avance, ecrase, pond, et tout l'Essaim tient a elle. RE : echelle du modele
const RE=1.4;
class Reine{
  constructor(scene,ombres,re=RE){this.re=re;this.vif=false;this.nom='Reine';this.lots=[0,1,2,3].map(l=>new LotFourmi(scene,ombres,'reine',l,1));this.lo=new LotFourmi(scene,ombres,'reine',1,1,true);this.p=new V3();this.n=new V3(0,1,0);this.q=new T.Quaternion();this.m=M.reine;this.mo=0;const P=this.m.os.p;
    // Zones touchees : centre dans le modele, rayon, coefficient
    const g=P[9],t=P[1],b=this.m.points;this.Z=[[t.clone().lerp(b.gueule,.55),2.5,1],[P[0].clone(),2.3,.22],[g.clone().lerp(b.acide,.36),3.3,1.5],[g.clone().lerp(b.acide,.72),2.7,1.5]];this.ha=P[0].y*this.re}
  naitre(){Object.assign(this,{vif:true,mo:0,cap:0,pv:56000*1.2*G_ESSAIM.force*(.4+.6*G_P.dif.m),t:0,ph:0,am:0,pond:9,cri:16,crache:12,frappe:0,ft:3,e:0,bl:0,tet:0,ma:0,ab:0,pas:0,v:0,mas:0});this.pvm=this.pv;const x=20,z=-240;this.p.set(x,sol(x,z),z);G_SON?.a('reine_cri',x,Y0+40,z,3);G_SISMIQUE=1}
  centre(o){return o.set(this.p.x,this.p.y+this.ha,this.p.z)}
  monde(v,o){return o.copy(v).multiplyScalar(this.re).applyQuaternion(this.q).add(this.p)}
  ligne(a,d,L,ep){let m=-1;for(const z of this.Z){const c=this.monde(z[0],RV1),t=raySph(a,d,c.x,c.y,c.z,z[1]*this.re+ep);if(t>=0&&t<L&&(m<0||t<m)){m=t;this.zt=z}}return m}
  zone(x,y,z,R,D,o){let f=0,m=null;for(const q of this.Z){const c=this.monde(q[0],RV2),d=hypot(c.x-x,c.y-y,c.z-z)-q[1]*this.re;if(d<R&&q[2]>=f){f=q[2];m=q}}if(!m)return 0;this.zt=m;return this.blesser(D*(D<100?.75:1),{...o,z:1})}
  blesser(d,o={}){if(!this.vif)return 0;const c=this.zt?.[2]??.3;this.pv-=d*c;this.bl=1-this.pv/this.pvm;if(random()<(o.z?.6:.25)){const q=this.monde((this.zt||this.Z[1])[0],T3);G_FX.sucs(q.x+autour0(1.6),q.y+autour0(1.2),q.z+autour0(1.6),-(o.dx||0),.4,-(o.dz||0),c>1?1.4:.6,2)}G_HUD?.geant(this);if(this.pv<=0){this.mourir();return 1}return 0}
  mourir(){this.vif=false;this.mo=.001;G_SON?.a('reine_cri',this.p.x,this.p.y,this.p.z,3);G_TEMPS.ralentir(.25,1.1);G_P?.reineMorte()}
  maj(dt,J){
    const p=this.p,TP=U.temps.value;if(this.mo){this.mo+=dt;this.am*=exp(-dt*3);if(this.mo<3.6&&random()<dt*7){const q=this.monde(choix(this.Z)[0],T3);G_FX.sucs(q.x,q.y,q.z,autour0(1),1.3,autour0(1),4,3);G_SON?.a('eclate',q.x,q.y,q.z,1.5);G_FX.sec=max(G_FX.sec,.5)}if(this.mo>1.5&&!this.tomb){this.tomb=1;G_FX.sec=1.2;G_SON?.a('chute_corps',p.x,p.y,p.z,3);G_SON?.a('ecroule',p.x,p.y,p.z,1.5);G_FX.poussiere(p.x,sol(p.x,p.z),p.z,20,70,3);G_ESSAIM.zone(p.x,p.y,p.z,15,400,{brule:false});G_FORT.zone(p.x,p.y+2,p.z,12,600)}return}
    if(!this.vif)return;this.t+=dt;const d=hypot(p.x,p.z-4),dj=hypot(J.p.x-p.x,J.p.z-p.z);let v=d>25?(d>120?7.5:4.0):0,ux,uz;if(d>150){let k=0,b=1e9;ROUTE.forEach((r,i)=>{const e=hypot(r[0]-p.x,r[1]-p.z);if(e<b){b=e;k=i}});const r=ROUTE[min(ROUTE.length-1,k+1)];ux=r[0]-p.x;uz=r[1]-p.z}else{ux=-p.x;uz=4-p.z}const cv=atan2(ux,uz);
    if(this.frappe>0)v=0;this.cap=angle(this.cap+lim(angle(cv-this.cap),-.5*dt,.5*dt));this.v+=(v-this.v)*vers(1.6,dt);p.x+=sin(this.cap)*this.v*dt;p.z+=cos(this.cap)*this.v*dt;const s=6.2*this.re,cx=sin(this.cap),cz=cos(this.cap),y1=sol(p.x+cx*s,p.z+cz*s),y2=sol(p.x-cx*s,p.z-cz*s),y3=sol(p.x+cz*s,p.z-cx*s),y4=sol(p.x-cz*s,p.z+cx*s);p.y+=((y1+y2+y3+y4)/4+.3*this.re-p.y)*vers(3,dt);
    const nx=-(y1-y2)/(2*s)*cx-(y3-y4)/(2*s)*cz,nz=-(y1-y2)/(2*s)*cz+(y3-y4)/(2*s)*cx;T1.set(nx,1,nz).normalize();this.n.lerp(T1,vers(2.5,dt)).normalize();this.am+=(min(1,this.v/4.2)-this.am)*vers(4,dt);this.ph=(this.ph+this.v*dt*.60/((this.m.foulee1??7.6)*this.re))%1;
    const k=floor(this.ph*2);if(k!==this.pas&&this.v>.5){this.pas=k;G_SON?.a('reine_pas',p.x,p.y,p.z,2);G_FX.sec=max(G_FX.sec,min(.75,10/(8+dj)));G_SISMIQUE=max(G_SISMIQUE,.8);const c=k?1:-1;for(const [f,l] of [[6.5*this.re,c*7*this.re],[-7*this.re,c*6.4*this.re],[.5*this.re,-c*8.6*this.re]]){const x=p.x+cx*f+cz*l,z=p.z+cz*f-cx*l;G_FX.poussiere(x,sol(x,z),z,4.6,9,1.5);G_FORT.zone(x,praticable(x,z)+1,z,3.2,240);G_TERRAIN.creuser(x,z,2,.6);G_ESSAIM.zone(x,sol(x,z),z,2.4,500,{brule:false,sansSouffle:1});if(hypot(J.p.x-x,J.p.z-z)<3.6)J.blesser(60,x,z,14)}}
    this.e-=dt;if(this.e<0){this.e=.3;G_FORT.zone(p.x+cx*7*this.re,p.y+4,p.z+cz*7*this.re,5.6,110);G_DECOR?.zone(p.x,p.y+2,p.z,13,400)}
    // Ponte : des ouvrieres tombent de l'abdomen
    this.pond-=dt;if(this.pond<0){this.pond=11;G_SON?.a('reine_ponte',p.x,p.y,p.z,1.8);const c=G_CERVEAU.coh({mode:'champ',champ:0,vue:60,vit:1.1});for(let i=0;i<14;i++)apres(i*.11+.01,()=>{if(!this.vif)return;const q=this.monde(this.m.points.acide,T3),j=G_ESSAIM.naitre(0,q.x,q.z,c,{y:q.y,cap:random()*6});if(j>=0){fEt[j]=2;fVX[j]=autour0(9);fVZ[j]=autour0(9);fVY[j]=hasard(2,8);fSon[j]=.4}G_FX.sucs(q.x,q.y,q.z,0,-.3,0,1.2,1.2)})}
    this.ab+=((this.pond<1.2||this.pond>9.6?.35:0)-this.ab)*vers(3,dt);
    // Cri : l'Essaim entier accelere
    this.cri-=dt;if(this.cri<0){this.cri=24;this.criT=1.8;G_SON?.a('reine_cri',p.x,p.y,p.z,2.6);G_FX.sec=1;J.secouer(.6);for(const c of COHORTES)if(c&&!c.libre){c.v0??=c.vit??1;c.vit=c.v0*1.35}apres(7,()=>{for(const c of COHORTES)if(c?.v0){c.vit=c.v0}})}this.criT=max(0,(this.criT||0)-dt);
    this.crache-=dt;if(this.crache<0&&dj<85&&dj>14){this.crache=9;for(let i=0;i<7;i++)apres(i*.13+.01,()=>{if(!this.vif)return;const q=this.monde(this.m.points.gueule,T3).clone(),t=max(1.4,dj/30),tx=J.p.x+J.v.x*t*.5+autour0(7),tz=J.p.z+J.v.z*t*.5+autour0(7);G_ESSAIM.crachats.push({p:q,v:new V3((tx-q.x)/t,(praticable(tx,tz)-q.y)/t+8*t,(tz-q.z)/t),d:30*G_ESSAIM.degats,t:0});G_SON?.a('crachat',q.x,q.y,q.z,1.6)})}
    // Frappe : elle leve la tete, et l'abat
    this.ft-=dt;const g=this.monde(this.m.points.gueule,T4),dg=hypot(g.x-J.p.x,g.z-J.p.z);if(this.frappe<=0&&this.ft<0&&dg<11&&!J.mort){this.frappe=1.5;G_SON?.a('soldate_cri',p.x,p.y,p.z,2)}if(this.frappe>0){const av=this.frappe;this.frappe-=dt;if(av>.62&&this.frappe<=.62){const x=p.x+cx*12*this.re,z=p.z+cz*12*this.re;G_FX.sec=1.2;G_FX.poussiere(x,sol(x,z),z,10,32,2);G_TERRAIN.creuser(x,z,5,1.4);G_FORT.zone(x,sol(x,z)+1,z,6.5,420);G_SON?.a('chute_corps',x,p.y,z,2.5);/* La machoire s'abat au sol : elle ne touche pas ce qui vole au-dessus */if(hypot(J.p.x-x,J.p.z-z)<8.5&&J.p.y-sol(x,z)<8)J.blesser(85*(G_P?.d?1:.75),x,z,18)}if(this.frappe<=0)this.ft=4}
    const tv=this.frappe>.62?-.75*doux((1.5-this.frappe)/.5):this.frappe>0?.55:this.criT>0?-.55:.05*sin(TP*1.1);this.tet+=(tv-this.tet)*vers(this.frappe>0&&this.frappe<.7?22:4,dt);this.ma+=((this.criT>0||this.frappe>0?1:.25+.2*sin(TP*2))-this.ma)*vers(6,dt);
  }
  dessiner(cam){
    for(const l of this.lots)l.debut();this.lo.debut();if(this.vif||this.mo){const p=this.p,o=[0,0,0,1];const sc=sin(this.cap),cc=cos(this.cap),m=T1.set(sc,0,cc),n=this.n;m.addScaledVector(n,-m.dot(n)).normalize();const l=T2.crossVectors(n,m);MTA.makeBasis(l,n,m);this.q.setFromRotationMatrix(MTA);const re=this.mo?doux((this.mo-.4)/2.4)*.55:0,y=p.y-(this.mo?doux((this.mo-.8)/.9)*this.ha*.72:0),d=p.distanceTo(cam.position);
      const pose=t=>{const a=t.t,o=t.k++*20;a[o]=p.x;a[o+1]=y;a[o+2]=p.z;a[o+3]=this.re;a[o+4]=this.q.x;a[o+5]=this.q.y;a[o+6]=this.q.z;a[o+7]=this.q.w;a[o+8]=this.ph;a[o+9]=this.am*7.6;a[o+10]=0;a[o+11]=this.criT>0?.35:.03;a[o+12]=this.ma;a[o+13]=this.ab;a[o+14]=re;a[o+15]=this.tet;a[o+16]=0;a[o+17]=floor(lim(this.bl,0,.99)*15)+.37;a[o+18]=0;a[o+19]=1};pose(this.lots[d<55?0:d<130?1:d<270?2:3]);pose(this.lo)}for(const l of this.lots)l.fin();this.lo.fin();
  }
}
const MTA=new T.Matrix4();
// ---------- La pondeuse : elle ne s'interesse a personne. Elle suit sa route, s'arrete, pond, repart. La toucher ne fait que l'agacer
class Pondeuse extends Reine{
  constructor(scene,ombres){super(scene,ombres,.86);this.nom='Pondeuse'}
  get la(){return this.vif||this.mo>0&&this.mo<4}
  naitre(P,nb,o={}){const [x,z]=P[0];Object.assign(this,{vif:true,mo:0,tomb:0,P,k:1,nb,pondus:0,o,cap:atan2(P[1][0]-x,P[1][1]-z),pv:(o.tuer?125000:90000)*G_ESSAIM.force*(.4+.6*G_P.dif.m),t:0,ph:0,am:0,pondT:0,pose:0,frappe:0,ft:3,e:0,bl:0,tet:0,ma:0,ab:0,pas:0,v:0,mas:0,criT:0,cri:hasard(12,18)});this.pvm=this.pv;this.p.set(x,sol(x,z),z);this.n.set(0,1,0);G_SON?.a(SONS.pondeuse_cri?'pondeuse_cri':'reine_cri',x*.6,Y0+30,z*.6,2)}
  mourir(){this.vif=false;this.mo=.001;G_SON?.a(SONS.pondeuse_cri?'pondeuse_cri':'reine_cri',this.p.x,this.p.y,this.p.z,3,.85);G_TEMPS.ralentir(.3,.9);G_P?.pondeuseMorte?.()}
  maj(dt,J){
    if(this.mo){super.maj(dt,J);return}if(!this.vif||G_P.phase==='camp')return;const p=this.p,TP=U.temps.value;this.t+=dt;const q=this.P[this.k],dx=q[0]-p.x,dz=q[1]-p.z,d=hypot(dx,dz),dj=hypot(J.p.x-p.x,J.p.z-p.z);let v=this.pondT>0||this.frappe>0?0:5.6;
    if(d<5&&this.pondT<=0){const dern=this.k===this.P.length-1;if(!this.pose&&!dern&&this.pondus<this.nb&&dedans(p.x,p.z)){this.pondT=6.5;this.pose=1}else{this.pose=0;if(dern){if(this.o.tuer){this.k=1;this.nb=min(12,this.nb+2)}else{this.vif=false;G_HUD?.dire('Elle est repartie vers la montagne',3);return}}else this.k++}}
    // Elle s'accroupit, l'abdomen se contracte, et la ponte colle au sol derriere elle
    if(this.pondT>0){const av=this.pondT;this.pondT-=dt;if(av>2.4&&this.pondT<=2.4){const o=this.monde(this.m.points.acide,T3),x=o.x,z=o.z;for(let i=0;i<14;i++)G_FX.sucs(o.x+autour0(1.4),o.y,o.z+autour0(1.4),autour0(.3),-.6,autour0(.3),2,1.6);G_SON?.a('reine_ponte',x,p.y,z,2);if(G_CERVEAU.pondre(x,z,this.o.eclot||70,null)){this.pondus++;G_HUD?.venue?.(x,z)}}}
    const cv=atan2(dx,dz);if(v||this.frappe>0)this.cap=angle(this.cap+lim(angle((this.frappe>0?atan2(J.p.x-p.x,J.p.z-p.z):cv)-this.cap),-.42*dt,.42*dt));this.v+=(v-this.v)*vers(1.2,dt);p.x+=sin(this.cap)*this.v*dt;p.z+=cos(this.cap)*this.v*dt;
    const re=this.re,s=6.2*re,cx=sin(this.cap),cz=cos(this.cap),y1=sol(p.x+cx*s,p.z+cz*s),y2=sol(p.x-cx*s,p.z-cz*s),y3=sol(p.x+cz*s,p.z-cx*s),y4=sol(p.x-cz*s,p.z+cx*s),ac=this.pondT>0?sin(PI*lim((6.5-this.pondT)/6.5,0,1)):0;p.y+=((y1+y2+y3+y4)/4+.3*re-ac*1.5*re-p.y)*vers(2.6,dt);
    const nx=-(y1-y2)/(2*s)*cx-(y3-y4)/(2*s)*cz,nz=-(y1-y2)/(2*s)*cz+(y3-y4)/(2*s)*cx;T1.set(nx-cx*.16*ac,1,nz-cz*.16*ac).normalize();this.n.lerp(T1,vers(2,dt)).normalize();this.am+=(min(1,this.v/3.6)-this.am)*vers(3,dt);this.ph=(this.ph+this.v*dt*.60/((this.m.foulee1??7.6)*re))%1;
    const k=floor(this.ph*2);if(k!==this.pas&&this.v>.5){this.pas=k;G_SON?.a(SONS.pondeuse_pas?'pondeuse_pas':'reine_pas',p.x,p.y,p.z,1.7);G_FX.sec=max(G_FX.sec,min(.5,6/(8+dj)));G_SISMIQUE=max(G_SISMIQUE,.55);const c=k?1:-1;for(const [f,l] of [[6.5*re,c*7*re],[-7*re,c*6.4*re],[.5*re,-c*8.6*re]]){const x=p.x+cx*f+cz*l,z=p.z+cz*f-cx*l;G_FX.poussiere(x,sol(x,z),z,3.4,7,1.3);if(dedans(x,z)){G_FORT.zone(x,praticable(x,z)+1,z,2.4,200);G_TERRAIN.creuser(x,z,1.4,.35)}if(hypot(J.p.x-x,J.p.z-z)<2.8)J.blesser(48,x,z,14)}}
    this.cri-=dt;if(this.cri<0){this.cri=hasard(22,32);this.criT=1.6;G_SON?.a(SONS.pondeuse_cri?'pondeuse_cri':'reine_cri',p.x,p.y,p.z,1.7)}this.criT=max(0,this.criT-dt);
    // Trop pres d'elle apres l'avoir blessee : la tete s'abat
    this.ft-=dt;const g=this.monde(this.m.points.gueule,T4),dg=hypot(g.x-J.p.x,g.z-J.p.z);if(this.frappe<=0&&this.ft<0&&this.bl>.01&&dg<9&&!J.mort&&!(this.pondT>0)){this.frappe=1.5;G_SON?.a('soldate_cri',p.x,p.y,p.z,2)}
    if(this.frappe>0){const av=this.frappe;this.frappe-=dt;if(av>.62&&this.frappe<=.62){const x=p.x+cx*12*re,z=p.z+cz*12*re;G_FX.sec=1;G_FX.poussiere(x,sol(x,z),z,7,24,2);G_TERRAIN.creuser(x,z,3.4,1);G_SON?.a('chute_corps',x,p.y,z,2.2);if(hypot(J.p.x-x,J.p.z-z)<6&&J.p.y-sol(x,z)<6)J.blesser(62,x,z,18)}if(this.frappe<=0)this.ft=4}
    this.ab+=((ac>.3?.42+.2*sin(TP*4):.04*sin(TP*.9))-this.ab)*vers(4,dt);const tv=this.frappe>.62?-.75*doux((1.5-this.frappe)/.5):this.frappe>0?.55:this.criT>0?-.5:.08*sin(TP*.7)+.05*sin(TP*1.9);this.tet+=(tv-this.tet)*vers(this.frappe>0&&this.frappe<.7?22:3,dt);this.ma+=((this.criT>0||this.frappe>0?1:.2+.15*sin(TP*1.4))-this.ma)*vers(5,dt)}
}
let G_PONDEUSE=null;

// ===== 69-colosse.js
// Les colosses : vingt-six metres d'armure et de chair. Treize plaques a arracher, des bras et des jambes qui cedent, un canon qui porte loin.
// Ils marchent avec l'armee depuis les cols, et se demontent au fusil de precision bien avant d'arriver.
const NCOL=8,NPLA=16,PLAQUES=[ // os, os qui la porte, resistance, nom
  ['p_casque','tete',420],['p_torse_g','torse',820],['p_torse_d','torse',820],['p_dos','torse',900],['p_ceinture','bassin',700],['p_epaule_g','bras1_g',560],['p_epaule_d','bras1_d',560],['p_avant_g','bras2_g',460],['p_avant_d','bras2_d',460],['p_cuisse_g','cuisse_g',760],['p_cuisse_d','cuisse_d',760],['p_tibia_g','tibia_g',600],['p_tibia_d','tibia_d',600]];
const IPL=Object.fromEntries(PLAQUES.map((p,i)=>[p[0],i])),CV=[1,2,3,4,5,6].map(()=>new V3()),QCO=new T.Quaternion(),CLOTS={L:null};
// Avant l'arrivee du vrai modele : le meme squelette, en blocs
function doublureOs(nom,os,blocs,points){if(M[nom])return;const g=blocs.map(([o,c,t,b])=>{const q=new T.BoxGeometry(...t);q.translate(...c);return [q,os.findIndex(k=>k[0]===o),b||0]}),P=[],N=[],X=[],C=[],E=[],I=[];for(const [q,k,b] of g){const n0=P.length/3,p=q.attributes.position,n=q.attributes.normal;for(let i=0;i<p.count;i++){P.push(p.getX(i),p.getY(i),p.getZ(i));N.push(n.getX(i),n.getY(i),n.getZ(i));X.push(b,0,k,0);const v=b?230:os[k][0].startsWith('p_')?70:130;C.push(v,v*.92,v*.8,0);E.push(b?255:0,0,0,0)}for(const i of q.index.array)I.push(n0+i)}
  const a={position:new T.Float32BufferAttribute(P,3),normal:new T.Float32BufferAttribute(N,3),aX:new T.Uint8BufferAttribute(X,4),couleur:new T.Uint8BufferAttribute(C,4,true),lueurS:new T.Uint8BufferAttribute(E,4,true)},l={a,index:new T.BufferAttribute(new Uint32Array(I),1),n:P.length/3,nt:I.length};M[nom]={nom,lods:[l,l,l,l],os:{noms:os.map(o=>o[0]),parent:os.map(o=>o[1]?os.findIndex(k=>k[0]===o[1]):-1),p:os.map(o=>new V3(...o[2])),i:Object.fromEntries(os.map((o,i)=>[o[0],i]))},points:Object.fromEntries(Object.entries(points).map(([k,v])=>[k,new V3(...v)]))}}
const doublureColosse=()=>{const O=[['bassin','',[0,12.6,0]],['torse','bassin',[0,14.4,0]],['tete','torse',[0,22.4,.6]]];for(const [h,s] of [['g',1],['d',-1]])O.push(['bras1_'+h,'torse',[s*4,20.6,0]],['bras2_'+h,'bras1_'+h,[s*5,15.4,0]],[h==='g'?'main_g':'canon','bras2_'+h,[s*5.6,10.4,.4]]);for(const [h,s] of [['g',1],['d',-1]])O.push(['cuisse_'+h,'bassin',[s*1.7,12.2,0]],['tibia_'+h,'cuisse_'+h,[s*1.9,6.4,.3]],['pied_'+h,'tibia_'+h,[s*2,1.1,-.1]]);const c={p_casque:[0,23.8,.6],p_torse_g:[1.5,18.8,1.9],p_torse_d:[-1.5,18.8,1.9],p_dos:[0,18.6,-1.9],p_ceinture:[0,12.8,1.4],p_epaule_g:[4.6,20.4,0],p_epaule_d:[-4.6,20.4,0],p_avant_g:[5.4,13,.2],p_avant_d:[-5.4,13,.2],p_cuisse_g:[1.9,9.4,1.2],p_cuisse_d:[-1.9,9.4,1.2],p_tibia_g:[2,3.8,1],p_tibia_d:[-2,3.8,1]};for(const p of PLAQUES)O.push([p[0],p[1],c[p[0]]]);
  const B=[['bassin',[0,12.6,0],[4,2.6,2.6]],['torse',[0,18,0],[5.4,7,3.2]],['tete',[0,23.6,.5],[1.7,2.2,1.9]]];for(const [h,s] of [['g',1],['d',-1]])B.push(['bras1_'+h,[s*4.5,18,0],[1.6,5.4,1.6]],['bras2_'+h,[s*5.3,12.9,.2],[1.4,5.2,1.4]],[h==='g'?'main_g':'canon',[s*5.7,9,.4],[1.6,3,1.6],h==='d'?2:0],['cuisse_'+h,[s*1.8,9.3,0],[2,6,2]],['tibia_'+h,[s*1.95,3.8,.1],[1.6,5.6,1.6]],['pied_'+h,[s*2,.6,.7],[2,1.2,3.6]]);const T_={p_casque:[2.3,2.4,2.4],p_dos:[5,6,.6],p_torse_g:[2.8,6,.6],p_torse_d:[2.8,6,.6],p_ceinture:[4.4,2.8,.5],p_epaule_g:[2.6,3,2.8],p_epaule_d:[2.6,3,2.8],p_avant_g:[2,4,2],p_avant_d:[2,4,2],p_cuisse_g:[2.4,4.8,.8],p_cuisse_d:[2.4,4.8,.8],p_tibia_g:[2.1,4.6,.7],p_tibia_d:[2.1,4.6,.7]};for(const p of PLAQUES)B.push([p[0],c[p[0]],T_[p[0]]]);doublureOs('colosse',O,B,{bouche:[-5.7,7.4,.4],oeil:[0,23.9,1.6],coeur:[0,18,0],genou_g:[1.9,6.4,.9],genou_d:[-1.9,6.4,.9]})};
class Colosse{
  constructor(){this.vif=false;this.nom='Colosse';this.P=new Pose('colosse');this.p=new V3();this.q=new T.Quaternion();this.mo=0;this.pl=new Float32Array(PLAQUES.length);this.pp=[new V3(),new V3()];this.colosse=1;
    // Capsules touchees, deduites du squelette : os, depart, arrivee, rayon, plaque, coefficient de la chair
    const o=M.colosse.os,p=n=>o.p[o.i[n]],y=(n,d)=>p(n).clone().add(new V3(0,d,0)),ep=p('bras1_g').x,Z=this.Z=[];this.tt=p('tete').y+1.25;Z.push({n:'tete',a:y('tete',.6),b:y('tete',1.9),r:1.45,pl:0,c:2.3});Z.push({n:'torse',a:y('bassin',2.6),b:y('tete',-2),r:ep*.66,pl:1,c:1.25,tr:1});Z.push({n:'bassin',a:y('bassin',-.4),b:y('bassin',.9),r:ep*.52,pl:4,c:1});
    for(const h of ['g','d']){Z.push({n:'bras1_'+h,a:p('bras1_'+h),b:p('bras2_'+h),r:1.35,pl:IPL['p_epaule_'+h],c:.8,me:'bras_'+h});Z.push({n:'bras2_'+h,a:p('bras2_'+h),b:p(h==='g'?'main_g':'canon'),r:1.2,pl:IPL['p_avant_'+h],c:.8,me:'bras_'+h});Z.push({n:'cuisse_'+h,a:p('cuisse_'+h),b:p('tibia_'+h),r:1.65,pl:IPL['p_cuisse_'+h],c:.8,me:'jambe_'+h});Z.push({n:'tibia_'+h,a:p('tibia_'+h),b:p('pied_'+h),r:1.35,pl:IPL['p_tibia_'+h],c:.8,me:'jambe_'+h})}
    for(const z of Z){z.A=new V3();z.B=new V3()}this.hb=p('cuisse_g').y;this.lc=p('cuisse_g').distanceTo(p('tibia_g'));this.lt=p('tibia_g').distanceTo(p('pied_g'));this.hp=p('pied_g').y;
  }
  // voie : par ou il descend. avance : part du chemin deja faite
  naitre(voie,avance=0,o={}){
    const f=G_ESSAIM.force*([G_P?.g<12?.38:.48,.95,.74][G_P?.d]??1);Object.assign(this,{fige:0,vif:true,et:'marche',t:0,voie:NV.indexOf(voie),s:0,lat:o.lat??autour0(26),v:0,ph:random(),cap:0,pan:0,til:0,br:0,ge:0,chu:0,mo:0,bl:0,feu:hasard(3,7),ch:0,sal:0,arr:0,rage:0,force:f,etour:0,penche:0,dv:0,pas:[0,0],arret:o.arret??hasard(112,150),k:0,vu:0,tombe:0,cib:null,rec:0,ec:0,zt:null,zd:null,dirV:0,dernier:null,moi:0,eux:0,qui:undefined});this.L=G_MAREE.L[this.voie];this.s=this.L*avance;this.pv=this.pvm=7400*f;this.me={bras_g:1100*f,bras_d:1100*f,jambe_g:1700*f,jambe_d:1700*f};PLAQUES.forEach((p,i)=>this.pl[i]=p[2]*f);this.P.e.fill(1);this.placer(0);this.poser(0);
  }
  centre(o){return o.copy(this.Z[1].A).add(this.Z[1].B).multiplyScalar(.5)}
  monde(v,o){return o.copy(v).applyQuaternion(this.q).add(this.p)}
  point(os,n,o){return this.monde(this.P.point(os,M.colosse.points[n],o),o)}
  // ---------- Etre touche
  ligne(a,d,L,ep){
    if(!this.vif)return -1;const h=this.tt*.5,ox=this.p.x-a.x,oy=this.p.y+h-a.y,oz=this.p.z-a.z,pr=ox*d.x+oy*d.y+oz*d.z;if(pr<-20||pr>L+20||ox*ox+oy*oy+oz*oz-pr*pr>(h+3)**2)return -1;let m=-1;this.zt=null;
    for(const z of this.Z){if(z.me&&this.me[z.me]<=0&&(z.me.startsWith('bras')||z.n.startsWith('tibia')))continue;const t=rayCaps(a,d,z.A,z.B,z.r+ep);if(t>=0&&t<L&&(m<0||t<m)){m=t;this.zt=z;this.zd=d}}if(this.zt){this.zx=a.x+d.x*m;this.zy=a.y+d.y*m;this.zz=a.z+d.z*m}return m;
  }
  zone(x,y,z,R,D,o={}){if(!this.vif)return 0;let k=0,n=0;for(const q of this.Z){if(q.me&&this.me[q.me]<=0)continue;const c=RV1.set(x,y,z),u=lim(RV2.copy(c).sub(q.A).dot(CV[0].copy(q.B).sub(q.A))/CV[0].lengthSq(),0,1);CV[1].copy(q.A).addScaledVector(CV[0],u);const d=CV[1].distanceTo(c)-q.r;if(d>R)continue;this.zt=q;this.zd=CV[2].copy(CV[1]).sub(c).normalize();this.zx=CV[1].x;this.zy=CV[1].y;this.zz=CV[1].z;k|=this.blesser(D*(1-.5*max(0,d)/R)*(n++?.45:1),{...o,genre:'souffle'});if(!this.vif)break}return k}
  // Une balle legere s'ecrase sur la dalle. Une balle lourde la fait sauter
  blesser(d,o={}){
    if(!this.vif)return 0;/* Qui a fait le travail : le joueur, ou les machines du camp */if(!o.par||o.par==='poste')this.moi+=d;else this.eux+=d;const z=this.zt||this.Z[1],f=this.force;let i=z.pl;if(z.tr){const c=cos(this.cap+this.pan),s=sin(this.cap+this.pan),dx=o.dx??this.zd?.x??0,dz=o.dz??this.zd?.z??0,av=dx*s+dz*c,la=(this.zx-this.p.x)*c-(this.zz-this.p.z)*s;i=av>.15?3:la>0?1:2}
    const g=o.genre,x=this.zx??this.p.x,y=this.zy??this.p.y+14,w=this.zz??this.p.z;this.vu=4;G_HUD?.geant(this);
    if(this.pl[i]>0){const k=(o.brise||1)*(g==='rail'?1.35:g==='precision'?1.5:g==='souffle'?.95:g==='arc'?.35:g==='feu'?.10:.42);this.pl[i]-=d*k;this.dernier=[i,this.pl[i]/(PLAQUES[i][2]*f)];for(let q=0;q<(d>60?9:2);q++)G_FX.p(ETINCELLE,x,y,w,autour0(12)-(o.dx||0)*6,hasard(-2,11),autour0(12)-(o.dz||0)*6,hasard(.3,.8),d>60?.12:.05,.02,3,1.9,.7,1,1,16,.03);if(d>60)G_FX.p(FUMEE,x,y,w,autour0(3),hasard(0,3),autour0(3),1.4,.7,4,.24,.22,.20,.6,1.4);if(random()<(d>60?1:.25))G_SON?.a('ricochet',x,y,w,d>60?1.6:.8,.7);
      if(this.pl[i]<=0)this.arracher(i,o);else d*=.05;if(this.pl[i]>0)return this.saigner(d,o)}
    // La chair : elle eclate, et les membres cedent
    if(z.me){this.me[z.me]-=d;if(this.me[z.me]<=0)this.rompre(z.me,o)}const n=d>60?5:1;for(let q=0;q<n;q++)G_FX.sucs(x+autour0(.6),y+autour0(.6),w+autour0(.6),-(o.dx||0),.35,-(o.dz||0),d>60?2.2:.7,d>60?2.6:1);if(d>60)G_SON?.a('impact_chair',x,y,w,1.8,.6);return this.saigner(d*z.c*(o.tete&&z.n==='tete'?1.3:1),o);
  }
  saigner(d,o){this.pv-=d;this.bl=1-this.pv/this.pvm;if(d>this.pvm*.045){this.etour=max(this.etour,.5);this.penche=lim(this.penche+(o.dx?.22:.1),0,.5);if(random()<.4)G_SON?.a('colosse_cri',this.p.x,this.p.y+20,this.p.z,1.2)}if(this.pv<=0){this.mourir(o);return 1}return 0}
  arracher(i,o={}){
    this.pl[i]=0;const [n,os]=PLAQUES[i],P=this.P,k=P.i(n);if(P.e[k]>0){P.e[k]=0;const w=this.monde(P.p[k],new V3());CLOTS.L?.plaque(n,w,QA.copy(this.q).multiply(P.q[k]).clone(),(o.dx||0)*hasard(4,9)+autour0(5),hasard(3,9),(o.dz||0)*hasard(4,9)+autour0(5),o.par);for(let q=0;q<26;q++)G_FX.p(q%3?DEBRIS:ETINCELLE,w.x+autour0(1.6),w.y+autour0(1.6),w.z+autour0(1.6),autour0(13),hasard(0,14),autour0(13),hasard(.8,2.2),q%3?hasard(.12,.5):.10,.05,...(q%3?[.07,.065,.06]:[3.2,1.8,.6]),1,.15,20,0,1);for(let q=0;q<7;q++)G_FX.p(FUMEE,w.x+autour0(2),w.y+autour0(2),w.z+autour0(2),autour0(4),hasard(0,4),autour0(4),hasard(1.6,3),1.4,hasard(5,8),.27,.25,.22,.6,1.2);G_FX.sucs(w.x,w.y,w.z,-(o.dx||0),.4,-(o.dz||0),3,3);G_FX.lumiere(w.x,w.y,w.z,500,1,.6,.25,40,9)}
    G_SON?.a('plaque_casse',this.p.x,this.p.y+15,this.p.z,2);if(o.par!=='tour'){G_P?.plaque?.();G_TEMPS.ralentir(.55,.12)}this.etour=max(this.etour,.6);this.penche=min(.6,this.penche+.25);
  }
  rompre(me,o={}){
    this.me[me]=0;const P=this.P,h=me.slice(-1),b=me.startsWith('bras'),L=b?['bras2_'+h,h==='g'?'main_g':'canon']:['tibia_'+h,'pied_'+h];for(const p of b?['p_avant_'+h]:['p_tibia_'+h])if(this.pl[IPL[p]]>0)this.arracher(IPL[p],o);for(const n of L)P.e[P.i(n)]=0;const w=this.monde(P.p[P.i(L[0])],new V3());for(let q=0;q<8;q++)G_FX.sucs(w.x,w.y,w.z,autour0(1),.5,autour0(1),4,3.4);for(let q=0;q<18;q++)G_FX.p(DEBRIS,w.x,w.y,w.z,autour0(9),hasard(2,12),autour0(9),2,hasard(.3,.9),.2,.20,.19,.09,1,.15,20,0,1);G_SON?.a('colosse_cri',this.p.x,this.p.y+20,this.p.z,2);G_SON?.a('eclate',w.x,w.y,w.z,2,.5);G_G('colosse',b?h==='d'?'Canon arraché':'Bras arraché':'Jambe brisée');if(!b&&!this.genou){this.genou=h;this.et='genou';this.t=0}
  }
  mourir(o={}){if(!this.vif)return;this.vif=false;this.qui=o.par;this.mo=.001;this.et='mort';this.av=(o.dx||0)*sin(this.cap)+(o.dz||0)*cos(this.cap)>0?1:-1;if(!o.dx&&!o.dz)this.av=1;G_SON?.a('colosse_mort',this.p.x,this.p.y+18,this.p.z,3);G_TEMPS.ralentir(.3,.7);G_P?.colosseMort?.(this,o)}
  // ---------- Vivre
  placer(dt){ // Sur la voie, comme l'armee ; puis sur la plaine, droit vers la butte
    const p=this.p;if(this.s<this.L){this.s=min(this.L,this.s+this.v*dt);const u=this.s/this.L,a=G_MAREE.lire(this.voie,u,MA1),b=G_MAREE.lire(this.voie,min(1,u+12/this.L),MA2);let dx=b[0]-a[0],dz=b[1]-a[1];const l=hypot(dx,dz)||1;if(l>.01){this.dx=dx/l;this.dz=dz/l}p.x=a[0]-this.dz*this.lat;p.z=a[1]+this.dx*this.lat;this.dirV=atan2(this.dx,this.dz)}
    p.y+=((sol(p.x,p.z))-p.y)*(dt?vers(4,dt):1);
  }
  maj(dt,J){
    const p=this.p;if(this.mo){this.agoniser(dt);return}if(!this.vif)return;if(this.fige){this.t+=dt;this.poser(dt);return}this.t+=dt;this.vu=max(0,this.vu-dt);this.etour=max(0,this.etour-dt);this.penche*=exp(-dt*2.2);const dj=hypot(J.p.x-p.x,J.p.z-p.z),db=hypot(p.x,p.z-4);
    // Ou il va : il s'arrete a portee pour tirer, puis avance encore ; sans canon, il vient ecraser
    let ve=0,cv=this.cap;if(this.et!=='genou'&&this.etour<=0){if(this.s<this.L){ve=9.4;cv=this.dirV??0;if(this.L-this.s>40&&random()<dt*.02)G_SON?.a('colosse_cri',p.x,p.y+20,p.z,1.4)}else{const but=this.me.bras_d<=0||this.rage?0:this.arret,X=but?0:(dj<90?J.p.x:0),Z=but?0:(dj<90?J.p.z:4),d=hypot(X-p.x,Z-p.z);cv=atan2(X-p.x,Z-p.z);if(db>but+(but?0:9)&&d>7)ve=but?6.4:7.4;else if(but){this.arr+=dt;if(this.arr>26){this.arr=0;this.arret=max(this.rage?38:46,this.arret-34)}cv=atan2(J.p.x-p.x,J.p.z-p.z)}}}
    // A genou, il se traine encore vers la plaine : on ne va jamais le chercher au loin
    if(this.et==='genou'&&this.ge>=1&&this.etour<=0&&(this.s<this.L||db>(this.rage?70:118))){ve=2.4*(.6+.6*sin(this.t*2.1));if(this.s>=this.L)cv=atan2(-p.x,4-p.z);else cv=this.dirV??0}
    this.v+=(ve-this.v)*vers(1.4,dt);this.cap=angle(this.cap+lim(angle(cv-this.cap),-.7*dt,.7*dt));if(this.s<this.L)this.placer(dt);else{p.x=lim(p.x+sin(this.cap)*this.v*dt,-247,247);p.z=lim(p.z+cos(this.cap)*this.v*dt,-247,247);p.y+=(sol(p.x,p.z)-p.y)*vers(4,dt)}
    this.ph+=this.v*dt/this.pasL();for(let k=0;k<2;k++){const u=((this.ph+k*.5)%1+1)%1,b=u<.6?1:0;if(b&&!this.pas[k]&&this.v>1)this.fouler(k,J);this.pas[k]=b}
    if(this.et==='genou'){this.ge=min(1,this.ge+dt*.9);if(this.ge>=1&&!this.gc){this.gc=1;G_SON?.a('chute_corps',p.x,p.y,p.z,3);G_FX.poussiere(p.x,p.y,p.z,9,26,1.6);G_FX.sec=max(G_FX.sec,12/(12+dj))}}
    this.tirer(dt,J,dj);
    this.ec=(this.ec||0)-dt;if(this.ec<0&&this.s>=this.L){this.ec=.35;G_FORT.zone(p.x,p.y+6,p.z,3.4,90);G_DECOR?.zone(p.x,p.y+2,p.z,5,200);for(const t of G_TOURS.L)if(t.pv>0&&hypot(t.x-p.x,t.z-p.z)<4)G_TOURS.blesser(G_TOURS.L.indexOf(t),300,p.x,p.z)}
    this.poser(dt);
  }
  pasL(){return 17}
  // Chaque pas enfonce la terre et tue ce qui est dessous
  fouler(k,J){const c=cos(this.cap),s=sin(this.cap),l=(k?-1:1)*2,x=this.p.x+c*l+s*4,z=this.p.z-s*l+c*4,d=hypot(J.p.x-x,J.p.z-z),y=sol(x,z);G_SON?.a('colosse_pas',x,y,z,2.2);G_SISMIQUE=max(G_SISMIQUE,.9/(1+d*.012));G_FX.poussiere(x,y,z,6.5,d<320?14:6,1.4);if(this.s<this.L-6)return;G_TERRAIN.creuser(x,z,2.4,.5);G_ESSAIM.zone(x,y,z,3,900*this.force,{brule:false,sansSouffle:1,par:'colosse',geants:false});G_FORT.zone(x,praticable(x,z)+1,z,3.6,340);G_FX.sec=max(G_FX.sec,min(.7,9/(9+d)));if(d<4.2&&!J.mort&&J.p.y-y<6)J.blesser(80*G_ESSAIM.degats,x,z,20)}
  // Le canon : il vise, se charge avec une lueur qui grandit, puis tire trois fois
  tirer(dt,J,dj){
    if(this.me.bras_d<=0||!enBataille()){this.br+=(0-this.br)*vers(2,dt);if(!enBataille()){this.ch=0;this.cib=null;this.sal=0;this.feu=max(this.feu,3)}return}const p=this.p,loin=hypot(p.x,p.z)>340;this.feu-=dt;
    if(!this.ch&&(loin||this.etour>0)){this.br+=((loin?0:.6)-this.br)*vers(2,dt);return}
    if(this.feu<2.4&&!this.cib){const L=[[J.p.x,J.p.y+1.4,J.p.z,J.mort?0:1]];for(const r of G_ROBOTS?.L||[])if(r.pv>0)L.push([r.p.x,r.p.y+3.4,r.p.z,.8]);for(const o of G_FORT.tours())L.push([o.x,o.y+6,o.z,.6]);let t=0;for(const l of L)t+=l[3];let u=random()*t,c=L[0];for(const l of L){u-=l[3];if(u<=0){c=l;break}}this.cib=c===L[0]?'J':c}
    if(!this.cib)return;const X=this.cib==='J'?J.p.x:this.cib[0],Y=this.cib==='J'?J.p.y+1.2:this.cib[1],Z=this.cib==='J'?J.p.z:this.cib[2],a=atan2(X-p.x,Z-p.z);this.pan+=lim(angle(a-this.cap-this.pan),-1.1*dt,1.1*dt);this.pan=lim(this.pan,-1.2,1.2);this.br+=(1-this.br)*vers(2.6,dt);const d=hypot(X-p.x,Z-p.z);this.til+=(atan2(Y-(p.y+18-this.ge*5),d)-this.til)*vers(3,dt);
    if(this.feu<1.25&&!this.ch){this.ch=.001;G_SON?.a('colosse_charge',p.x,p.y+16,p.z,2)}if(this.ch){this.ch+=dt;const b=this.point('canon','bouche',CV[3]),u=min(1,this.ch/1.2);G_FX.p(HALO,b.x,b.y,b.z,0,0,0,.05,1.5+5*u*u,1+4*u,2.6*u,1.1*u,.18*u,1);if(random()<dt*50){const q=random()*TAU,r=6*(1-u*.6);G_FX.p(ETINCELLE,b.x+cos(q)*r,b.y+autour0(r),b.z+sin(q)*r,-cos(q)*r*2.6,0,-sin(q)*r*2.6,.38,.14,.03,3,1.3,.25,1,0,0,.04)}G_FX.lumiere(b.x,b.y,b.z,900*u*u,1,.5,.12,60,12)}
    if(this.feu<=0){const b=this.point('canon','bouche',CV[3]).clone(),v=125,t=b.distanceTo(CV[4].set(X,Y,Z))/v,av=this.cib==='J'?.55*t:0,D=new V3(X+J.v.x*av*(this.cib==='J'?1:0)+autour0(1.6+d*.012),Y-.6,Z+J.v.z*av*(this.cib==='J'?1:0)+autour0(1.6+d*.012)).sub(b).normalize();G_ARMES.pr.push({ty:'bolide',p:b,v:D.multiplyScalar(v),t:0,R:5.4,D:26*G_ESSAIM.degats*(G_P?.d?1:.75)});G_SON?.a('colosse_tir',b.x,b.y,b.z,2.4);G_FX.p(ECLAT,b.x,b.y,b.z,0,0,0,.10,2,6,3,1.4,.3,1);G_FX.lumiere(b.x,b.y,b.z,2600,1,.5,.14,90,10);for(let i=0;i<12;i++)G_FX.p(FUMEE,b.x,b.y,b.z,D.x*hasard(.02,.2)+autour0(4),autour0(4),D.z*hasard(.02,.2)+autour0(4),hasard(1,2.4),1.4,6,.2,.17,.13,.6,1.4);this.rec=1;
      if(++this.sal<3){this.feu=.42;this.ch=.8}else{this.sal=0;this.ch=0;this.cib=null;this.feu=hasard(6.5,10)*([1.9,1.1,1][G_P?.d]??1)/(this.rage?1.5:1)}}
    this.rec=max(0,(this.rec||0)-dt*3);
  }
  // ---------- Le corps : pieds poses au sol, bassin qui porte, buste qui vise
  poser(dt){
    const P=this.P.repos(),o=P.o,am=min(1,this.v/5),ph=this.ph*TAU,g=doux(this.ge),TP=U.temps.value,m=this.mo?doux(min(1,this.mo/1.2)):0,h=this.genou,sg=h==='g'?1:-1;this.q.setFromAxisAngle(HAUT,this.cap);
    const pl=this.penche,bob=(cos(ph*2)*.35-.45)*am-(h?g*(this.lt+this.hp-1.2):0);P.d[0].set(sin(ph)*.5*am,bob,0);P.tourne('bassin',.05*am+pl*.3+(h?.12*g:0),sin(ph)*.10*am,-sin(ph)*.05*am+(h?sg*.16*g:0));P.tourne('torse',.06*am-pl*.7+.03*sin(TP*.9)+(this.br>.2?-.05:0)+m*.4,this.pan*.75-sin(ph)*.14*am*(1-this.br),sin(ph)*.05*am-(h?sg*.12*g:0));P.tourne('tete',-this.til*.4-.05+.05*sin(TP*.7)+pl*.4,this.pan*.25+.12*sin(TP*.37)*(1-this.br),0);
    const ba=sin(ph)*.42*am;P.tourne('bras1_g',-ba*.9-.08+m*.5,0,.10+.04*sin(TP));P.tourne('bras2_g',-.28-.18*am-(h&&g>.5?.3:0),0,0);const b=doux(this.br),re=(this.rec||0);P.tourne('bras1_d',ba*.9*(1-b)-(1.02+this.til)*b+re*.22+m*.5,.0,-.10*(1-b)-.05*b);P.tourne('bras2_d',-.28*(1-b)-.52*b,0,0);P.calcul();
    for(const [n,k,c] of [['g',1,0],['d',-1,.5]]){const ip=o.i['pied_'+n],R=o.p[ip];if(h===n){P.ik('cuisse_'+n,'tibia_'+n,R,CV[0].set(R.x+k*.4,this.hp*.4+1.2,R.z-2.6),CV[1].set(k*.2,-.2,1));for(const [q,a] of [['p_cuisse_'+n,0],['p_tibia_'+n,0],['pied_'+n,0]])P.suit(q);continue}
      let u=((this.ph+c)%1+1)%1,zz,hh=0,le=0;const A=this.pasL()*.3;if(u<.6)zz=mix(A,-A,u/.6);else{const w=(u-.6)/.4,e=w*w*(3-2*w);zz=mix(-A,A,e);hh=sin(PI*w)*2.6;le=sin(PI*w)}zz*=am;hh*=am;le*=am;if(h){zz=2.6*g+zz*(1-g);hh=0}const x=R.x*(1.05+.15*(1-am)),y=R.y+hh,Z=R.z+zz+k*.6*(1-am)*(h?0:1),c1=cos(this.cap),s1=sin(this.cap),dy=this.s<this.L?0:lim(sol(this.p.x+x*c1+Z*s1,this.p.z-x*s1+Z*c1)-this.p.y,-1.6,1.6);
      P.ik('cuisse_'+n,'tibia_'+n,R,CV[0].set(x,y+dy,Z),CV[1].set(k*.12,.05,1));P.suit('pied_'+n,QA.setFromEuler(EUL.set(le*.55,k*.10,0,'YXZ')));P.suit('p_cuisse_'+n);P.suit('p_tibia_'+n)}
    if(this.mo){const f=this.chu;QCO.setFromAxisAngle(CV[5].set(cos(this.cap),0,-sin(this.cap)),f*this.av*1.52);this.q.premultiply(QCO)}
    for(const z of this.Z){this.monde(P.point(z.n,z.a,CV[0]),z.A);this.monde(P.point(z.n,z.b,CV[0]),z.B)}
  }
  // Il vacille, puis tombe de toute sa hauteur
  agoniser(dt){
    const p=this.p;this.mo+=dt;if(this.mo<.9){this.poser(dt);if(random()<dt*9){const z=choix(this.Z);G_FX.sucs(z.A.x,z.A.y,z.A.z,autour0(1),.6,autour0(1),3,3)}return}if(!this.tombe){this.dv+=dt*(.25+2.6*sin(min(PI/2,this.chu*1.52+.12)));this.chu=min(1,this.chu+this.dv*dt*.62);if(this.chu>=1){this.tombe=1;const J=G_J.p;for(let k=0;k<6;k++){const u=k*4.4,x=p.x+sin(this.cap)*this.av*u,z=p.z+cos(this.cap)*this.av*u,y=sol(x,z),d=hypot(x-J.x,z-J.z);G_FX.poussiere(x,y,z,10,20,2);if(this.s>=this.L||max(abs(x),abs(z))<250){G_TERRAIN.creuser(x,z,3.4,.55);G_ESSAIM.zone(x,y+1,z,6.5,1200*this.force,{brule:false,pousse:22,haut:9,geants:false,par:this.qui});G_FORT.zone(x,y+1.5,z,5,700);if(d<6&&J.y-y<8)G_J.blesser(90,x,z,18);else if(d<16&&J.y-y<10)G_J.souffle(x,y+1,z,13)}else G_MAREE.zone(x,y,z,9,1200*this.force,{par:this.qui})}
          G_SON?.a('ecroule',p.x,p.y,p.z,3,.6);G_SON?.a('chute_corps',p.x,p.y,p.z,3,.6);const d=hypot(p.x-J.x,p.z-J.z);G_FX.sec=max(G_FX.sec,min(1.2,60/(40+d)));G_SISMIQUE=max(G_SISMIQUE,1)}this.poser(dt)}
    else if(this.mo>70){this.p.y-=dt*.5;if(this.mo>82){this.mo=0;this.et=''}}
  }
}
// Rayon contre une capsule, par le point le plus proche de l'axe : suffisant a cette taille
const RC1=new V3(),RC2=new V3(),rayCaps=(a,d,A,B,r)=>{const u=RC1.copy(B).sub(A),w=RC2.copy(a).sub(A),uu=u.dot(u),b=u.dot(d),ud=u.dot(w),dd=d.dot(w),D=uu-b*b;let s=D<1e-6?0:lim((ud-b*dd)/D,0,1);const cx=A.x+u.x*s-a.x,cy=A.y+u.y*s-a.y,cz=A.z+u.z*s-a.z,p=cx*d.x+cy*d.y+cz*d.z,q=cx*cx+cy*cy+cz*cz-p*p;return p<0||q>r*r?-1:max(0,p-sqrt(r*r-q))};
// ---------- L'affichage des colosses et des plaques tombees
class Colosses{
  constructor(scene,ombres){doublureColosse();const m=M.colosse;this.l=[0,1,2,3].filter(l=>l<m.lods.length).map(l=>new LotActeur(scene,ombres,'colosse',l,NCOL+NPLA,'bete'));this.L=Array.from({length:NCOL},()=>new Colosse());this.pl=Array.from({length:NPLA},()=>({a:0,P:new Pose('colosse'),p:new V3(),v:new V3(),w:new V3(),q:new T.Quaternion()}));this.k=0;CLOTS.L=this}
  vider(){for(const c of this.L){c.vif=false;c.mo=0;c.et='';c.genou=null;c.gc=0}for(const q of this.pl)q.a=0}
  naitre(v,a,o){const c=this.L.find(c=>!c.vif&&!c.mo)||this.L.filter(c=>c.mo).sort((a,b)=>b.mo-a.mo)[0];if(!c)return null;c.genou=null;c.gc=0;c.naitre(v,a,o);return c}
  get vivants(){let n=0;for(const c of this.L)if(c.vif)n++;return n}
  plaque(n,p,q,vx,vy,vz,par){const o=this.pl[this.k++%NPLA];o.a=2;o.par=par;o.n=n;o.p.copy(p);o.v.set(vx,vy,vz);o.w.set(autour0(2.4),autour0(2.4),autour0(2.4));o.q.copy(q);o.t=0;o.P.repos();o.P.e.fill(0);o.P.e[o.P.i(n)]=1;o.P.calcul().ecrire()}
  maj(dt){for(const o of this.pl){if(o.a!==2)continue;o.t+=dt;o.v.y-=21*dt;o.p.addScaledVector(o.v,dt);QA.set(o.w.x*dt*.5,o.w.y*dt*.5,o.w.z*dt*.5,1).normalize();o.q.premultiply(QA);const g=praticable(o.p.x,o.p.z)+.7;if(o.p.y<g){o.p.y=g;const v=-o.v.y;if(v>4){G_SON?.a('plaque_chute',o.p.x,g,o.p.z,1.6);G_FX.poussiere(o.p.x,g,o.p.z,4.5,12,1.2);if(max(abs(o.p.x),abs(o.p.z))<250){G_ESSAIM.zone(o.p.x,g,o.p.z,3.2,v*60*G_ESSAIM.force,{brule:false,pousse:14,haut:6,geants:false,par:o.par});G_TERRAIN.creuser(o.p.x,o.p.z,1.8,.4);if(hypot(G_J.p.x-o.p.x,G_J.p.z-o.p.z)<2.6)G_J.blesser(40,o.p.x,o.p.z,12)}else G_MAREE.zone(o.p.x,g,o.p.z,4,2000,{par:o.par})}o.v.y=v>3?v*.22:0;o.v.x*=.5;o.v.z*=.5;o.w.multiplyScalar(.4);if(v<3||o.t>8){o.a=1}}}}
  dessiner(cam){const c=cam.position,L=this.l,zo=tan(cam.fov*PI/360)/.6,niv=d=>L[min(L.length-1,d*zo<46?0:d*zo<150?1:d*zo<420?2:3)];for(const l of L)l.debut();
    for(const k of this.L){if(!k.vif&&!k.mo)continue;k.P.ecrire();const d=hypot(k.p.x-c.x,k.p.y+13-c.y,k.p.z-c.z);niv(d).ajoute(k.p.x,k.p.y,k.p.z,1,k.q,k.P.ligne,k.bl*.9,0,0)}
    for(const o of this.pl){if(!o.a)continue;const i=o.P.i(o.n),r=o.P.o.p[i],d=o.p.distanceTo(c);T1.copy(r).applyQuaternion(o.q);niv(d).ajoute(o.p.x-T1.x,o.p.y-T1.y,o.p.z-T1.z,1,o.q,o.P.ligne,.2,0,0)}for(const l of L)l.fin()}
}
const G_G=(ty,t)=>G_HUD?.dire(t,1.6);let G_COLOSSES=null;

// ===== 70-fort.js
// Tout ce qui tient debout et peut tomber : le puits, la caravane, et ce que le joueur construit. Elements prefractures. Chaque morceau a sa resistance, tient a ses voisins, et tombe s'il n'est plus porte.
// res : resistance par metre cube. air : les fourmis passent dessous. ancre : ce qui tient l'element (bas, bords)
// pvc : resistance d'un morceau, quand elle ne depend pas de son volume. mince : un treillis, l'Essaim passe a travers sans y grimper. marge : on grimpe le long du mur, pas du debord
const KIT={
  mur:{res:300},mur_meurtriere:{res:300},mur_angle:{res:420},sacs:{res:110,terre:1},barricade:{pvc:72,acier:1},plancher:{pvc:190,acier:1},conteneur:{res:90,acier:1},
  roulotte:{pvc:330,acier:1,seul:1},camion_9:{pvc:430,acier:1,seul:1},citerne_eau:{pvc:400,acier:1,seul:1},tente_camp:{pvc:110,seul:1},caisses_camp:{pvc:150,seul:1},
  ponte:{pvc:46,ennemi:1,terre:1,seul:1},tour_guet:{pvc:900,acier:1,mince:1,tour:1,seul:1},tour_haute:{pvc:1200,acier:1,mince:1,tour:1,seul:1},
  comptoir_armes:{pvc:300,seul:1},comptoir_chantier:{pvc:300,seul:1},comptoir_radio:{pvc:300,seul:1},
  puits_trepied:{pvc:380,acier:1,mince:1,seul:1},puits_derrick:{pvc:520,acier:1,mince:1,seul:1},puits_pompes:{pvc:820,seul:1},puits_passerelle:{pvc:380,acier:1,seul:1},puits_etage:{pvc:940,marge:5.3,seul:1},puits_phare:{pvc:760,marge:3.3,seul:1},
};
class Element{
  constructor(nom,x,y,z,a){
    this.nom=nom;this.K=KIT[nom];const m=this.m=M[nom].meta;this.x=x;this.y=y;this.z=z;this.a=a;this.c=cos(a);this.s=sin(a);this.q=new T.Quaternion().setFromAxisAngle(HAUT,a);this.C=m.cellules;this.n=this.C.length;this.plein=2**this.n-1;this.masque=this.plein;this.vif=this.n;this.sem=random();this.dg=0;[this.l,this.h,this.p]=m.boite;this.R=hypot(this.l,this.p)/2;
    this.pv=Float32Array.from(this.C,c=>this.K.pvc??max(9,this.K.res*max(.02,c.v??8*c.b[0]*c.b[1]*c.b[2])**.75));this.pv0=this.pv.slice();this.vol=this.C.reduce((s,c)=>s+(c.v||.1),0);this.porteurs=[];this.portes=[];
    if(!m.liens){m.liens=this.C.map((c,i)=>c.vo||this.C.map((d,j)=>j!==i&&[0,1,2].every(k=>abs(c.c[k]-d.c[k])<c.b[k]+d.b[k]+.06)?j:-1).filter(j=>j>=0));m.ancres=this.C.map(c=>this.K.bords?(abs(c.c[0])+c.b[0]>this.l/2-.35||abs(c.c[2])+c.b[2]>this.p/2-.35?1:0):c.sol??(c.c[1]-c.b[1]<.18?1:0));if(!m.ancres.some(v=>v))m.ancres[0]=1}
  }
  monde(p,o){return o.set(this.x+p[0]*this.c+p[2]*this.s,this.y+p[1],this.z-p[0]*this.s+p[2]*this.c)}
  dans(k){return this.masque>>k&1}
}
class Fort{
  constructor(scene,ombres){
    this.E=[];this.objets=[];this.lots={};for(const n of Object.keys(KIT))if(M[n])this.lots[n]=[0,1,2,3].filter(l=>l<max(1,M[n].lods.length)).map(l=>new LotPiece(scene,ombres,n,l,KIT[n].seul?6:l<2?160:260,{casc:l<2?3:2}));
    for(const n of ['phare_lampe','lampe_camp','caisse_mun','fut','gravat_1','gravat_2','gravat_3','gravat_4','gravat_5','tole_1','tole_2','poutrelle','sac_creve','projecteur','antenne'])if(M[n]&&!M[n].os)this.lots[n]=[0,1].map(l=>new LotPiece(scene,ombres,n,l,n.startsWith('gravat')?160:24,{casc:3}));
    this.construire();
  }
  el(nom,x,y,z,a=0,base=Y0){if(!M[nom])return null;const e=new Element(nom,x,base+y,z,a);this.E.push(e);const k=this.cle(x,z);let l=this.cas.get(k);if(!l)this.cas.set(k,l=[]);l.push(e);this.Rm=max(this.Rm,e.R);return e}
  // Les elements sont ranges par cases de huit metres : une balle ne regarde que ce qu'elle longe
  cle(x,z){return floor((x+256)/8)+floor((z+256)/8)*64}
  autour(x,z,R,L=[]){R+=this.Rm;for(let b=floor((z-R+256)/8);b<=floor((z+R+256)/8);b++)for(let a=floor((x-R+256)/8);a<=floor((x+R+256)/8);a++){const l=this.cas.get(a+b*64);if(l)for(const e of l)if(e.vif)L.push(e)}return L}
  // Elements dont la case est a moins de Rm du rayon, sans doublon
  long(a,d,L){const R=[],m=this.Rm+.5,n=++this.tic,h=hypot(d.x,d.z),pas=h>1e-4?6/h:1e9;for(let t=0;;t=min(L,t+pas)){const x=a.x+d.x*t,z=a.z+d.z*t;for(let b=floor((z-m-4+256)/8);b<=floor((z+m+4+256)/8);b++)for(let c=floor((x-m-4+256)/8);c<=floor((x+m+4+256)/8);c++){const k=c+b*64;if(this.vues[k]===n)continue;if(k>=0&&k<4096)this.vues[k]=n;const l=this.cas.get(k);if(l)for(const e of l)if(e.vif)R.push(e)}if(t>=L||t>420)break}return R}
  construire(){
    this.E=[];this.O=[];this.objets=[];this.cas=new Map();this.Rm=4;this.tic=0;this.vues=new Int32Array(4096);G_BASE.construire(this);this.rasteriser(-40,40,-40,40);
  }
  retirer(e){e.vif=0;e.masque=0;const j=this.E.indexOf(e);if(j>=0)this.E.splice(j,1);const c=this.cas.get(this.cle(e.x,e.z)),q=c?c.indexOf(e):-1;if(q>=0)c.splice(q,1)}
  // Qui porte quoi : un element tombe quand ce qui le porte a disparu
  // L'etage porte le phare par sa terrasse, pas par son parapet
  porter(L,T_=L){for(const a of L)for(const b of T_)if(a!==b&&abs(b.y+(b.nom==='puits_etage'?3:b.h)-a.y)<.12&&abs(a.x-b.x)<(a.l+b.l)/2+.4&&abs(a.z-b.z)<max(a.p,a.l)/2+max(b.p,b.l)/2+.4&&hypot(a.x-b.x,a.z-b.z)<a.R+b.R*.9){a.porteurs.push(b);b.portes.push(a)}for(const a of L)a.nPort=a.porteurs.length}
  // ---------- Construire : les pieces descendent et se verrouillent une a une, sous le feu
  plan(k){
    return k==='mur'?[['mur',-1.5,0,0,0],['mur_meurtriere',1.5,0,0,0]]:[[M[k]?k:'sacs',0,0,0,0]];
  }
  // Deux murs ont le droit de se toucher par le bout, pas de se croiser : on regarde le milieu et les quarts de la piece
  libre(k,x,z,a=0,h=0){const l=(LONG[k]||6)/2,P=k==='plancher'?[[0,0],[-2.4,-2.4],[2.4,-2.4],[-2.4,2.4],[2.4,2.4],[0,2.4],[0,-2.4],[2.4,0],[-2.4,0]]:[[0,0],[-l*.55,0],[l*.55,0]],c=cos(a),s=sin(a),y=sol(x,z)+h;return !P.some(([u,v])=>{const X=x+u*c+v*s,Z=z-u*s+v*c;return this.autour(X,Z,.6).some(e=>e.y<y+1.6&&e.y+e.h>y+.35&&this.ecart(e,X,Z)<.45)})}
  // Distance d'un point au pied d'une grande piece, posee de travers ou non
  ecart(e,x,z){const X=x-e.x,Z=z-e.z;return hypot(max(0,abs(X*e.c-Z*e.s)-e.l/2),max(0,abs(X*e.s+Z*e.c)-e.p/2))}
  batir(k,x,z,a,net=false,h0=0){
    const P=this.plan(k),c=cos(a),s=sin(a);let y=-1e9;for(const [,u,,w] of P)y=max(y,sol(x+u*c+w*s,z-u*s+w*c));const voisins=h0?this.autour(x,z,4.4).filter(e=>e.nom==='plancher'&&abs(e.y+e.h-y-h0)<.9):null;y=h0?max(-1e9,...voisins.map(e=>e.y+e.h)):y-.12;if(y<-1e8)y=sol(x,z)+h0;const lot={k,x,z,y,a,h0,h:TAILLES[k]?.[1]??2,E:[],n:P.length};this.O.push(lot);
    P.forEach(([n,u,v,w,b],i)=>(net?(_,f)=>f():apres)(.05+i*.16,()=>{if(!this.O.includes(lot))return;const e=this.el(n,x+u*c+w*s,v,z-u*s+w*c,a+b,y);if(!e)return;e.pop=net?1:0;e.lot=lot;lot.E.push(e);this.porter([e],voisins||lot.E);if(voisins&&!e.nPort)e.nPort=1;
      // Rien ne tient en l'air : une piece dont les appuis sont deja tombes ne se pose pas
      if(v+h0>.5){this.aVerifier.add(e);if(!e.porteurs.some(p=>p.vif>p.n*.34)){e.masque=0;e.vif=0;e.nPort=max(1,e.nPort);return}}if(net){if(i===P.length-1){lot.fait=1;this.sale(x,z,6)}return}G_SON?.a('construire',e.x,e.y+1,e.z,.9);G_FX.poussiere(e.x,e.y+.1,e.z,1.6,3);if(i===P.length-1)this.sale(x,z,5)}));return lot}
  // Le plus haut plancher a portee, dont on touche le pied : le bond y devient un elan. h : hauteur a gravir
  // Le plus haut plancher ou la tour a portee, dont on touche le pied : le bond y devient un elan
  tourDe(p){let m=null,mt=0;for(const o of this.O){const T_=PONTS[o.k];if(!T_||abs(p.x-o.x)>T_[1]+3.4||abs(p.z-o.z)>T_[1]+3.4||o.E.length<o.n||!o.E.some(e=>e.vif>e.n*.34))continue;const t=o.y+T_[0],h=t-p.y;if(h>3&&h<13&&(!m||t>mt)){m=o;mt=t}}return m?{x:m.x,z:m.z,a:m.a||0,y:mt-7.2,h:7.2,T:m.k!=='plancher',R:PONTS[m.k][1]+.85}:null}
  surTour(p){for(const o of this.O){const T_=PONTS[o.k];if(T_&&T_[0]>3&&abs(p.x-o.x)<T_[1]+1&&abs(p.z-o.z)<T_[1]+1&&p.y>o.y+T_[0]-.6)return 1}return 0}
  // Ce que les colosses visent : le puits, et les planchers en hauteur
  tours(){const L=[{x:0,y:Y0,z:0}];for(const o of this.O)if(PONTS[o.k]?.[0]>3&&o.E.some(e=>e.vif>e.n*.34))L.push({x:o.x,y:o.y+PONTS[o.k][0]-6,z:o.z});else if(o.k==='plancher'&&o.y>sol(o.x,o.z)+2&&o.E.some(e=>e.vif>e.n*.34))L.push({x:o.x,y:o.y-3.6,z:o.z});return L}
  reinit(){this.aVerifier.clear();this.aRefaire=null;this.tRas=0;this.muet=false;this.construire()}
  // Reecrit la surface praticable a partir du sol et de tous les morceaux encore en place
  rasteriser(x0,x1,z0,z1){
    const i0=lim(floor((x0-MX)*2),0,MN-1),i1=lim(ceil((x1-MX)*2),0,MN-1),j0=lim(floor((z0-MX)*2),0,MN-1),j1=lim(ceil((z1-MX)*2),0,MN-1);for(let j=j0;j<=j1;j++)for(let i=i0;i<=i1;i++){const k=i+j*MN;HS[k]=H[k];LISSE[k]=0}
    const marque=(cx,cz,hx,hz,c,s,top,f)=>{const ex=abs(hx*c)+abs(hz*s),ez=abs(hx*s)+abs(hz*c);for(let j=max(j0,floor((cz-ez-MX)*2));j<=min(j1,ceil((cz+ez-MX)*2));j++)for(let i=max(i0,floor((cx-ex-MX)*2));i<=min(i1,ceil((cx+ex-MX)*2));i++){const X=MX+(i+.5)*MP-cx,Z=MX+(j+.5)*MP-cz,u=X*c-Z*s,v=X*s+Z*c;if(abs(u)>hx||abs(v)>hz)continue;const k=i+j*MN,t=f?f(u,v):top;if(t>HS[k]){HS[k]=t;if(t>H[k]+.55)LISSE[k]=1}}};
    for(const e of this.E){if(!e.vif||e.K.air||e.K.mince||e.x+e.R<x0-1||e.x-e.R>x1+1||e.z+e.R<z0-1||e.z-e.R>z1+1)continue;
      if(e.K.rampe&&e.vif>=e.n*.55){marque(e.x,e.z,e.l/2,e.p/2,e.c,e.s,0,(u,v)=>e.y+e.h*lim(.5-v/e.p,0,1));continue}
      for(let k=0;k<e.n;k++){if(!e.dans(k))continue;const c=e.C[k];const g=e.K.marge;if(g){/* debord : seul ce qui est au-dessus du mur porte */const u=lim(c.c[0]-c.b[0],-g,g),v=lim(c.c[0]+c.b[0],-g,g),p=lim(c.c[2]-c.b[2],-g,g),q=lim(c.c[2]+c.b[2],-g,g);if(v-u<.3||q-p<.3)continue;const w=e.monde(T7.set((u+v)/2,c.c[1],(p+q)/2).toArray(),T1);marque(w.x,w.z,(v-u)/2,(q-p)/2,e.c,e.s,w.y+c.b[1]);continue}const w=e.monde(c.c,T1);marque(w.x,w.z,max(c.b[0]+.04,.27),max(c.b[2]+.04,.27),e.c,e.s,w.y+c.b[1])}}
    for(const o of this.objets)if(o.pv>0&&!o.plat&&o.y<Y0+3)marque(o.x,o.z,o.r*.9,o.r*.9,1,0,o.y+o.h);G_DECOR?.poserSur?.();
    for(let j=j0;j<=j1;j++)for(let i=i0;i<=i1;i++){const k=i+j*MN;if(HC[k])HS[k]+=HC[k]}
    G_CADAVRES?.tomber(x0,x1,z0,z1);passages(floor((x0+256)/4)-1,ceil((x1+256)/4)+1,floor((z0+256)/4)-1,ceil((z1+256)/4)+1);
  }
  sale(x,z,R){const s=this.aRefaire;if(!s)this.aRefaire=[x-R,x+R,z-R,z+R];else{s[0]=min(s[0],x-R);s[1]=max(s[1],x+R);s[2]=min(s[2],z-R);s[3]=max(s[3],z+R)}}
  // ---------- Casser
  detacher(e,k,vx,vy,vz){
    if(!e.dans(k))return;e.masque&=~(1<<k);e.vif--;if(this.muet){this.aVerifier.add(e);return}const c=e.C[k],g=c.g||c.c,w=e.monde(g,new V3());G_DEBRIS.ajoute(e.nom,k,g,c.b,w.x,w.y,w.z,e.q,vx+autour0(1.4),vy+hasard(0,1.5),vz+autour0(1.4),.45+.4*e.dg);
    if(e.K.acier)for(let i=0;i<5;i++)G_FX.p(ETINCELLE,w.x,w.y,w.z,vx+autour0(7),hasard(1,8),vz+autour0(7),hasard(.3,.8),.05,.02,3,1.8,.7,1,1,16,.04);G_FX.p(FUMEE,w.x,w.y,w.z,vx*.3+autour0(1),hasard(.3,1.5),vz*.3+autour0(1),hasard(1.2,2.6),.5,hasard(1.6,2.8),...(e.K.terre?[.33,.26,.17]:[.46,.44,.40]),.55,1.4);
    this.sale(e.x,e.z,e.R+.6);this.aVerifier.add(e);if(!e.br&&e.vif<e.n*.4&&/^mur|^barricade/.test(e.nom)){e.br=1;if(G_P?.phase==='vague')G_HUD?.alerte('breche',70)}
  }
  blesserCellule(e,k,d,vx=0,vy=0,vz=0){if(!e.dans(k)||e.K.ennemi||G_P?.phase!=='vague'&&G_P?.etat==='jeu')return false;/* Le camp tient mieux en contrat simple, et de mieux en mieux avec la campagne : il a ete rafistole */if(e.coeur&&d<1e5)d*=[.55,.75,.85][G_P?.d||0]*(1-.03*(G_P?.g||0));e.pv[k]-=d;e.dg=max(e.dg,min(.95,1-e.vif/e.n*.9+(1-e.pv[k]/e.pv0[k])*.12));if(e.pv[k]<=0){this.detacher(e,k,vx,vy,vz);return true}return false}
  // Tout morceau qui n'est plus relie a une ancre tombe ; un element dont les porteurs sont tombes s'ecroule
  verifier(){
    const L=[...this.aVerifier];this.aVerifier.clear();for(const e of L){if(!e.vif)continue;const porte=!e.nPort||e.porteurs.some(p=>p.vif>p.n*.34);
      if(!porte||e.vif<e.n*.22){this.ecrouler(e);continue}
      const vu=new Uint8Array(e.n),f=[];for(let k=0;k<e.n;k++)if(e.dans(k)&&e.m.ancres[k]){vu[k]=1;f.push(k)}while(f.length){const k=f.pop();for(const j of e.m.liens[k])if(!vu[j]&&e.dans(j)){vu[j]=1;f.push(j)}}for(let k=0;k<e.n;k++)if(e.dans(k)&&!vu[k])this.detacher(e,k,0,-1,0)}
    for(const e of L)if(!e.vif||e.vif<=e.n*.34)for(const p of e.portes)if(p.vif)this.aVerifier.add(p);
  }
  ecrouler(e){const v=e.vif;for(let k=0;k<e.n;k++)if(e.dans(k)){const c=e.C[k].c;this.detacher(e,k,(c[0]*e.c+c[2]*e.s)*.8,-.5,(-c[0]*e.s+c[2]*e.c)*.8)}if(v>3&&!this.muet){G_FX.poussiere(e.x,e.y,e.z,3.5,16,2);G_SON?.a('ecroule',e.x,e.y+1,e.z,min(1.6,.5+e.vol*.05));G_FX.sec=max(G_FX.sec,.8/(1+hypot(G_J.p.x-e.x,G_J.p.z-e.z)*.05))}for(const p of e.portes)if(p.vif)this.aVerifier.add(p)}
  zone(x,y,z,R,D,genre){
    if(G_P?.phase==='choix'&&G_P.etat==='jeu')return 0;
    let casse=0;for(const e of this.autour(x,z,R)){if(!e.vif||e.K.ennemi||hypot(e.x-x,e.z-z)>R+e.R||y>e.y+e.h+R||y<e.y-R)continue;for(let k=0;k<e.n;k++){if(!e.dans(k))continue;const c=e.C[k],w=e.monde(c.c,T1),dx=w.x-x,dy=w.y-y,dz=w.z-z,d=max(0,hypot(dx,dy,dz)-min(c.b[0],c.b[1])*.6);if(d>R)continue;const f=1-d/R,l=hypot(dx,dy,dz)||1;if(this.blesserCellule(e,k,D*f*hasard(.6,1.3),dx/l*f*13,abs(dy/l)*f*7+f*5,dz/l*f*13))casse++}}
    for(const o of this.objets)if(o.pv>0&&o.pv<1e8&&hypot(o.x-x,o.z-z)<R+o.r&&abs(o.y+.5-y)<R+1){o.pv-=D*.8;if(o.pv<=0)this.sauter(o)}if(casse&&genre!=='acide')G_SON?.a('mur_casse',x,y,z,min(1.4,.6+casse*.08));return casse;
  }
  sauter(o){if(o.saute)return;o.saute=true;apres(.08+random()*.16,()=>G_ARMES?.explosion(o.x,o.y+.5,o.z,6.5,260));this.sale(o.x,o.z,2)}
  // Une mandibule attaque ce qui est devant elle, a hauteur de tete
  mordre(x,z,D,fx,fz,esp){
    if(G_P?.phase==='choix'&&G_P.etat==='jeu')return 0;
    let m=null,mk=-1,b=2.6;const y=sol(x,z)+hasard(.4,esp===1?2.8:1.7);for(const e of this.autour(x,z,1.6)){if(!e.vif||e.K.air||e.K.ennemi||hypot(e.x-x,e.z-z)>e.R+1.6)continue;for(let k=0;k<e.n;k++){if(!e.dans(k))continue;const w=e.monde(e.C[k].c,T1),d=hypot(w.x-x,(w.y-y)*.8,w.z-z)-e.C[k].b[0]*.5;if(d<b){b=d;m=e;mk=k}}}
    if(!m)return;const w=m.monde(m.C[mk].c,T2),dx=x-fx,dz=z-fz,l=hypot(dx,dz)||1;if(random()<.6)G_FX.p(m.K.acier?ETINCELLE:FUMEE,w.x-dx/l*.3,w.y,w.z-dz/l*.3,autour0(2),hasard(0,2),autour0(2),.7,m.K.acier?.05:.25,m.K.acier?.02:.9,...(m.K.acier?[3,2,.8]:[.46,.44,.40]),m.K.acier?1:.4,2,m.K.acier?12:0,m.K.acier?.03:0);
    if(random()<.3)G_SON?.a(m.K.acier?'impact_metal':'impact_beton',w.x,w.y,w.z,.6);this.blesserCellule(m,mk,D,dx/l*hasard(2,5),hasard(1,3),dz/l*hasard(2,5));this.attaque=1;if(m.coeur){m.att=U.temps.value;G_P?.mordu?.(m)}
  }
  // La piece la plus haute du puits
  get haut(){let m=null;for(const e of this.E)if(e.coeur&&(!m||e.y>m.y))m=e;return m}
  // Ce qu'on defend : le puits et la caravane, chacun selon son poids. Part de matiere encore debout
  get coeur(){let a=0,b=0;for(const e of this.E)if(e.coeur){a+=e.vif/e.n*e.poids;b+=e.poids}return b?a/b:1}
  butsFort(){return G_BASE.buts()}
  // ---------- Rayons et contacts du joueur, morceau par morceau
  rayon(a,d,L){
    let b=L;this.vise=null;const f=(e,lx,ly,lz,dx,dy,dz,c,k)=>{let t0=0,t1=b;for(const [o,v,m,h] of [[lx,dx,c.c[0],c.b[0]],[ly,dy,c.c[1],c.b[1]],[lz,dz,c.c[2],c.b[2]]]){if(abs(v)<1e-7){if(abs(o-m)>h)return;continue}let p=(m-h-o)/v,q=(m+h-o)/v;if(p>q)[p,q]=[q,p];if(p>t0)t0=p;if(q<t1)t1=q;if(t0>t1)return}if(t0<b&&t0>0){b=t0;this.vise=[e,k]}};
    for(const e of this.long(a,d,L)){const ox=e.x-a.x,oy=e.y+e.h/2-a.y,oz=e.z-a.z,p=ox*d.x+oy*d.y+oz*d.z,R=hypot(e.R,e.h/2);if(p<-R||p>b+R||ox*ox+oy*oy+oz*oz-p*p>R*R)continue;const X=a.x-e.x,Z=a.z-e.z,lx=X*e.c-Z*e.s,lz=X*e.s+Z*e.c,dx=d.x*e.c-d.z*e.s,dz=d.x*e.s+d.z*e.c;
      if(e.K.rampe&&e.vif>=e.n*.55){f(e,lx,a.y-e.y,lz,dx,d.y,dz,{c:[0,e.h*.25,0],b:[e.l/2,e.h*.25,e.p/2]},0);continue}for(let k=0;k<e.n;k++)if(e.dans(k))f(e,lx,a.y-e.y,lz,dx,d.y,dz,e.C[k],k)}
    for(const o of this.objets){if(o.pv<=0)continue;const X=a.x-o.x,Z=a.z-o.z,A=d.x*d.x+d.z*d.z,B=X*d.x+Z*d.z,C=X*X+Z*Z-o.r*o.r,D=B*B-A*C;if(A<1e-7||D<0||C<0)continue;const t=(-B-sqrt(D))/A,y=a.y+d.y*t;if(t>0&&t<b&&y>o.y&&y<o.y+o.h){b=t;this.vise=[o,-1]}}
    if(G_DECOR){const t=G_DECOR.rayon(a,d,b);if(t<b){b=t;const o=G_DECOR.vise.o;this.vise=[{K:null,pv:1e9,roche:o?0:1,acier:o&&o.n!=='wagon'?1:0,decor:o},-1]}}return b;
  }
  // Repousse un cylindre (rayon r, hauteur h) hors des morceaux ; renvoie la hauteur du sol sous lui
  contact(p,r,h,marche=.52){
    let sup=sol(p.x,p.z)+(dedans(p.x,p.z)?lireG(HC,p.x,p.z)*.85:0),plaf=1e9;const L=[];for(const e of this.autour(p.x,p.z,r+.3))if(e.vif&&hypot(e.x-p.x,e.z-p.z)<e.R+r+.3&&p.y<e.y+e.h+.6&&p.y+h>e.y-.2)L.push(e);
    for(let it=0;it<2;it++)for(const e of L){const X=p.x-e.x,Z=p.z-e.z;let lx=X*e.c-Z*e.s,lz=X*e.s+Z*e.c;
      if(e.K.rampe&&e.vif>=e.n*.55){if(abs(lx)<e.l/2+r*.4&&abs(lz)<e.p/2+.2){const y=e.y+e.h*lim(.5-lz/e.p,0,1);if(y<=p.y+marche+.25){sup=max(sup,y)}else if(p.y+h>e.y&&lz<0){const q=e.p/2+r;lx+=lx>0?0:0;const ex=e.l/2+r-abs(lx);if(ex>0){lx+=sign(lx||1)*ex;p.x=e.x+lx*e.c+lz*e.s;p.z=e.z-lx*e.s+lz*e.c}}}continue}
      for(let k=0;k<e.n;k++){if(!e.dans(k))continue;const c=e.C[k],bas=e.y+c.c[1]-c.b[1],top=e.y+c.c[1]+c.b[1],dx=lx-c.c[0],dz=lz-c.c[2],qx=lim(dx,-c.b[0],c.b[0]),qz=lim(dz,-c.b[2],c.b[2]),vx=dx-qx,vz=dz-qz,d2=vx*vx+vz*vz;if(d2>r*r)continue;
        if(top<=p.y+marche){if(d2<(r*.8)**2)sup=max(sup,top);continue}if(bas>=p.y+h*.98){if(d2<(r*.7)**2)plaf=min(plaf,bas);continue}
        let nx,nz,m;if(d2>1e-8){const d=sqrt(d2);nx=vx/d;nz=vz/d;m=r-d}else{const a=c.b[0]-abs(dx),b=c.b[2]-abs(dz);if(a<b){nx=sign(dx||1);nz=0;m=a+r}else{nx=0;nz=sign(dz||1);m=b+r}}lx+=nx*m;lz+=nz*m;p.x=e.x+lx*e.c+lz*e.s;p.z=e.z-lx*e.s+lz*e.c}}
    for(const o of this.objets){if(o.pv<=0||o.y>p.y+h||o.y+o.h<p.y+.1)continue;const dx=p.x-o.x,dz=p.z-o.z,q=o.r+r,d=hypot(dx,dz);if(o.y+o.h<=p.y+marche){if(d<q*.9)sup=max(sup,o.y+o.h);continue}if(d<q){const l=d||.1;p.x=o.x+dx/l*q;p.z=o.z+dz/l*q}}
    this.plafond=plaf;if(G_DECOR)sup=G_DECOR.contact(p,r,h,marche,sup,p===G_J?.p);return p===G_J?.p&&G_SOLIDES?G_SOLIDES.contact(p,r,h,marche,sup):sup;
  }
  // Entre deux vagues : les morceaux tombes reprennent leur place, un par un
  reparer(e){if(e.K.ennemi)return false;if(e.nPort&&!e.porteurs.some(p=>p.vif>p.n*.34))return false;let k=-1;const J=G_J.p;for(let i=0;i<e.n;i++)if(!e.dans(i)&&(e.m.ancres[i]||e.m.liens[i].some(j=>e.dans(j)))){const c=e.C[i],w=e.monde(c.c,T1);if(hypot(w.x-J.x,w.z-J.z)<max(c.b[0],c.b[2])+.75&&w.y+c.b[1]>J.y&&w.y-c.b[1]<J.y+2.3)continue;k=i;break}if(k<0)return false;e.masque|=1<<k;e.vif++;e.pv[k]=e.pv0[k];e.dg*=.93;this.sale(e.x,e.z,e.R+.6);return true}
  maj(dt){for(const o of this.O)if(!o.fait){o.fait=o.E.length>=o.n;for(const e of o.E)if(e.pop<1){e.pop=min(1,e.pop+dt*5);o.fait=false}}if(this.aVerifier.size){this.verifier();const l=this.objets.find(o=>o.lampe),e=this.haut;if(l&&l.pv>0&&e&&e.vif<e.n*.45){l.pv=0;G_DEBRIS.ajoute('phare_lampe',-1,[0,1.1,0],[1.1,1.1,1.1],l.x,l.y+1,l.z,l.q,autour0(4),3,autour0(4))}}if(this.aRefaire&&(this.tRas=(this.tRas||0)-dt)<=0){const s=this.aRefaire;this.aRefaire=null;this.tRas=.18;this.rasteriser(...s)}this.attaque=max(0,(this.attaque||0)-dt)}
  dessiner(cam,fr){
    const c=cam.position,b=G_ESSAIM.bo,L=this.lots;for(const k in L)for(const l of L[k])l.debut();
    for(const e of this.E){if(!e.vif)continue;const d=hypot(e.x-c.x,e.y+e.h/2-c.y,e.z-c.z);b.center.set(e.x,e.y+e.h/2,e.z);b.radius=hypot(e.R,e.h/2);if(d>48&&!fr.intersectsSphere(b))continue;const l=L[e.nom],g=l[min(l.length-1,d<32?0:d<95?1:d<230?2:3)];const py=e.pop===undefined?0:(1-e.pop)**2*5;g.ajoute(e.x,e.y+py,e.z,1,e.q.x,e.q.y,e.q.z,e.q.w,e.masque,e.dg,e.sem,-1,0,0,0,1)}
    for(const o of this.objets){if(o.pv<=0||!L[o.nom])continue;const d=hypot(o.x-c.x,o.y-c.y,o.z-c.z);L[o.nom][d<48?0:1].ajoute(o.x,o.y,o.z,1,o.q.x,o.q.y,o.q.z,o.q.w,16777215,0,o.sem,-1,0,0,0,o.lu??1.6)}
    if(L.caisse_mun)for(const o of G_CERVEAU?.porteuses||[]){const i=o.i;if(fEt[i]!==1&&fEt[i]!==2)continue;const q=[0,0,0,1];G_ESSAIM.orienter(i,q,0);const h=2.3*fEch[i],x=fX[i]+fNX[i]*h-sin(fCap[i])*.6,y=fY[i]+fNY[i]*h,z=fZ[i]+fNZ[i]*h-cos(fCap[i])*.6;L.caisse_mun[hypot(x-c.x,z-c.z)<40?0:1].ajoute(x,y,z,1.5,q[0],q[1],q[2],q[3],16777215,0,.4,-1,0,0,0,3);G_FX.p(HALO,x,y+1.2,z,0,0,0,.05,1.6,1.4,2.4,1.3,.3,1)}G_DEBRIS.dessiner(cam,fr,L);for(const k in L)for(const l of L[k])l.fin();
  }
}
Fort.prototype.aVerifier=new Set();
// Hauteur du plancher, demi-largeur
const PONTS={plancher:[2.4,3],tour_guet:[6,2.2],tour_haute:[11,2.7]};
let G_J=null,G_ARMES=null;

// ===== 71-base.js
// Le camp : un trou de forage au centre du monde, une caravane autour, et ce que le joueur batit. Rien n'est prefait.
// Le puits grandit en cinq etats, montes sans rien couter quand une etape de la campagne est gagnee. Une position se note (x, s), s = z.
const CHAPITRES=[
  {nom:'La halte',txt:'Un trépied, une roulotte, trois Baudets. La planète n’a encore rien remarqué.',rayon:34},
  {nom:'Le campement',txt:'Le derrick est debout, le Comptoir passe acheter. La planète a remarqué.',rayon:42},
  {nom:'L’eau',txt:'La nappe est proche. Ce qui sort du nord n’est plus une famille, c’est un peuple.',rayon:52},
  {nom:'Le poste',txt:'Il pleut là où il ne pleut jamais. La planète s’énerve.',rayon:62},
  {nom:'La dernière escorte',txt:'Elle a fini de nous envoyer ses enfants. Elle vient elle-même.',rayon:76},
],
// pieces : modele, altitude. Baudets : combien travaillent. feu, allies : places que le camp peut nourrir
ETATS=[
  {nom:'Le trépied',txt:'Un trou, une poulie, un moteur qui tousse.',baudets:3,feu:1,allies:0,pieces:[['puits_trepied',0]]},
  {nom:'Le derrick',txt:'Quatorze mètres d’acier. Un Baudet de plus, deux tourelles de plus.',baudets:4,feu:3,allies:1,pieces:[['puits_derrick',0]]},
  {nom:'La salle des pompes',txt:'Des murs autour du puits, et une passerelle à trois mètres pour tirer.',baudets:5,feu:5,allies:3,pieces:[['puits_derrick',0],['puits_pompes',0],['puits_passerelle',0]]},
  {nom:'L’étage',txt:'Du béton, des meurtrières, une terrasse à six mètres.',baudets:6,feu:8,allies:5,pieces:[['puits_derrick',0],['puits_pompes',0],['puits_passerelle',0],['puits_etage',3]]},
  {nom:'Le phare',txt:'On le verra depuis l’autre bout de la plaine.',baudets:7,feu:12,allies:8,pieces:[['puits_derrick',0],['puits_pompes',0],['puits_passerelle',0],['puits_etage',3],['puits_phare',6]]},
],
// Les comptoirs du camp : ou l'on vient parler, et ce que ca ouvre
COMPTOIRS=[
  {k:'mission',m:'comptoir_radio',nom:'Mado, les contrats',x:-13.6,z:9.6,a:2.2,ax:2.6},{k:'armes',m:'comptoir_armes',nom:'Armurier',x:15.6,z:-5.2,a:-1.25,ax:2.6},{k:'batir',m:'comptoir_chantier',nom:'Chantier',x:-1.5,z:-15.2,a:0,ax:2.6},
],
// La caravane : modele, x, z, angle, poids dans ce qu'il faut defendre, chapitre d'arrivee
CONVOI=[
  ['roulotte',-12.8,1.4,PI-.35,2,0],['camion_9',13.0,3.4,.74,1.6,0],['citerne_eau',-6.6,15.8,1.2,1,0],['tente_camp',7.8,14.6,.3,0,0],['caisses_camp',-8.4,-8.0,.7,0,0],
  ['caisses_camp',17.4,12.6,-.5,0,1],['roulotte',19.4,-11.8,2.05,1,3],['citerne_eau',-19.8,-10.2,.5,.6,2],['tente_camp',-17.4,13.4,-.8,0,2],['camion_9',1.5,24.5,1.35,1,3],
],
LAMPES=[[-8.0,6.2],[7.6,-6.6],[1.8,18.4],[-15.6,-5.8],[17.2,7.6]],
// Ou les Baudets chargent, deposent et veillent au moteur
POSTES={charge:[[2.9,-3.0],[-3.0,-2.8],[3.1,2.9]],depot:[[8.0,.4],[-8.8,-2.4],[8.4,5.6]],foreur:[[2.5,.4,-PI/2],[-2.4,.6,PI/2],[.3,-2.6,0]]},
// Le cout d'une seconde passee a grimper un ouvrage du joueur : elles preferent faire le tour s'il est court
MUR_DUR=1.5,SEUIL=.42;
class Base{
  constructor(){this.terres=[];this.ch=0;this.etat_=0;this.neufs=[];this.dec=0}
  z(s){return s}
  s(z){return z}
  get C(){return CHAPITRES[this.ch]}
  get N(){return ETATS[this.etat_]}
  // Ou l'on a le droit de batir. L'emprise finale du puits reste libre
  permis(x,z,libre=G_P?.libre){if(abs(x)<7&&abs(z)<7||abs(x)<1.5&&z>0&&z<10.5)return false;return hypot(x,z)<(libre?112:this.C.rayon)}
  regler(ch,etat){this.ch=lim(ch,0,4);this.etat_=lim(etat??ch,0,4);G_TERRAIN.cours=this.dalles()}
  dalles(){const e=this.etat_;return e<1?[]:e<2?[[0,0,4.2,4.2,.62]]:e<3?[[0,0,7.6,7.6,.42]]:e<4?[[0,0,9.6,9.6,.36],[0,12,3.4,6,.5]]:[[0,0,11.5,11.5,.30],[0,14,4,8,.42]]}
  // ---------- Le puits, puis la caravane
  construire(F){
    const e=(n,x,y,z,a,w)=>{const q=F.el(n,x,y,z,a,sol(x,z)*(n.startsWith('puits')?0:1)+(n.startsWith('puits')?Y0:0)-.04);if(q){q.coeur=w>0;q.poids=w;q.camp=1}return q},P=this.N.pieces.filter(([n])=>M[n]),k=3/max(1,P.length);
    const L=P.map(([n,y])=>e(n,0,y,0,0,k)).filter(Boolean);F.porter(L);
    for(const c of COMPTOIRS)e(c.m,c.x,0,c.z,c.a,0);
    for(const [n,x,z,a,w,c] of CONVOI)if(c<=this.ch)e(n,x,0,z,a,w);
    const o=(nom,x,y,z,a,k={})=>{if(M[nom])F.objets.push({nom,x,y,z,a,q:new T.Quaternion().setFromAxisAngle(HAUT,a),pv:k.pv??1e9,sem:random(),r:k.r??1,h:k.h??2,...k})};
    for(const v of U.lampes.value)v.w=0;LAMPES.forEach(([x,z],i)=>{if(i<3+this.ch){const a=i*1.7,y=sol(x,z)-.05;o('lampe_camp',x,y,z,a,{r:.22,h:3.4,camp:1});if(M.lampe_camp)U.lampes.value[i].set(x+sin(a)*.5,y+3.22,z+cos(a)*.5,2.2)}});
    if(this.etat_===4)o('phare_lampe',0,Y0+14.0,0,0,{r:1.2,lampe:1})}
  // Le mat du drapeau, a cote du puits
  get mat(){return [9.4,-8.4]}
  // Ce que l'Essaim vient chercher : le puits, puis ce qui roule
  buts(){const L=[];for(const e of G_FORT.E)if(e.coeur&&e.vif>e.n*.25&&e.y<Y0+2)L.push(e.nom.startsWith('puits')?[0,0,0]:[e.x,e.z,.4]);return L.length?L:[[0,0,0]]}
  // ---------- Accrocher : le bout d'un mur va chercher le bout du mur voisin, un plancher s'aligne ou se pose sur l'autre
  bouts(o){const l=LONG[o.k];if(!l)return [];const c=cos(o.a)*l/2,s=sin(o.a)*l/2;return [[o.x+c,(o.s??o.z)-s],[o.x-c,(o.s??o.z)+s]]}
  accroche(k,p,a,L){
    const r={x:p.x,z:p.z,a,h:0,lie:false};
    if(LONG[k]){let b=1.9,m=null;const l=LONG[k]/2,E=[[cos(a)*l,-sin(a)*l],[-cos(a)*l,sin(a)*l]];for(const o of L){if(o.m||!LONG[o.k])continue;for(const [x,z] of this.bouts(o))for(const [u,v] of E){const d=hypot(p.x+u-x,p.z+v-z);if(d<b){b=d;m=[x,z,u,v,o.a]}}}
      if(m){const da=round(angle(a-m[4])/(PI/12))*(PI/12),na=angle(m[4]+da),s=m[2]*cos(a)-m[3]*sin(a)>0?1:-1;r.a=na;r.x=m[0]-s*cos(na)*l;r.z=m[1]+s*sin(na)*l;r.lie=true}}
    else if(k==='plancher'){let b=5.2,m=null;for(const o of L){if(o.m||o.k!=='plancher')continue;const c=cos(o.a),s=sin(o.a);for(const [u,v] of [[0,0],[6,0],[-6,0],[0,6],[0,-6]]){const x=o.x+u*c+v*s,z=o.s-u*s+v*c,d=hypot(p.x-x,p.z-z);if(u||v?d<min(b,3.3):d<min(b,2.7)){b=d;m={x,z,a:o.a,h:u||v?o.h||0:(o.h||0)+2.4,o}}}}
      if(m){Object.assign(r,{x:m.x,z:m.z,a:m.a,h:m.h,lie:true});while(L.some(o=>!o.m&&o.k==='plancher'&&hypot(o.x-r.x,o.s-r.z)<1&&abs((o.h||0)-r.h)<.5))r.h+=2.4;if(r.h>.1&&!L.some(o=>!o.m&&o.k==='plancher'&&hypot(o.x-r.x,o.s-r.z)<1&&abs((o.h||0)-r.h+2.4)<.5))r.h=0}}
    return r}
  // ---------- Ce que le joueur a bati. Chaque ouvrage : {k, x, s, a}, h s'il est en hauteur, m = 1 s'il est a terre
  // D'abord ce qui porte, du bas vers le haut, puis ce qui est porte
  // ---------- Le terrain modele : une butte a sommet plat, un fosse de sol meuble
  // La forme d'un ouvrage de terre : part de la hauteur finale, de 0 (sol d'origine) a 1. a : le cote de l'ennemi
  // La butte : un sommet plat de huit metres, trois talus francs, et une rampe douce derriere, par ou l'on monte
  forme(k,x,z,a){const c=cos(a),s=sin(a);return k==='butte'?(X,Z)=>{const n=gn(X*.55,Z*.55)*.35,u=(X-x)*c-(Z-z)*s,v=(X-x)*s+(Z-z)*c,q=hypot(max(0,abs(u)-4+n)/4.3,v>0?max(0,v-4+n)/4.3:max(0,-v-4+n)/8.6);if(q>=1)return 0;const f=1-q;return f>.9?1-(1-f)*(1-f)*5:f<.12?f*f*4.17:.06+(f-.12)*1.141}:(X,Z)=>{const n=gn(X*.8,Z*.8)*.3,u=(X-x)*c-(Z-z)*s,v=(X-x)*s+(Z-z)*c;return (1-rampe(abs(u)+n,4,7.2))*(1-rampe(abs(v)+n,2.4,5.6))}}
  get HT(){return {butte:3.7,fosse:-2.1}}
  terrasserUn(o,neuf=1){const x=o.x,z=o.s,yc=lireG(H0,x,z),F=this.forme(o.k,x,z,o.a||0),bu=o.k==='butte',yt=yc+this.HT[o.k];if(neuf)this.terres.push(o);G_TERRAIN.modeler(x,z,bu?13:9.4,(k,X,Z,y)=>{const f=F(X,Z);if(f<=.01)return y;if(bu){MEUBLE[k]=f<.96?1:0;SOLD[k*4]=max(SOLD[k*4],70*f);return max(y,mix(H0[k],yt,f))}if(f>.15)MEUBLE[k]=2;SOLD[k*4]=max(SOLD[k*4],230*f);return min(y,mix(H0[k],yt,f))});G_FORT.sale(x,z,bu?13:9)}
  oterTerre(o){const i=this.terres.indexOf(o);if(i<0)return;this.terres.splice(i,1);G_TERRAIN.modeler(o.x,o.s,13.4,(k,X,Z,y)=>{if(hypot(X-o.x,Z-o.s)>13.4)return y;MEUBLE[k]=0;SOLD[k*4]*=.4;return H0[k]});for(const t of this.terres)if(hypot(t.x-o.x,t.s-o.s)<28)this.terrasserUn(t,0);G_FORT.sale(o.x,o.s,14)}
  poser(L){this.terres.length=0;for(const o of L)if(DEFENSES[o.k]?.terre&&!o.m)this.terrasserUn(o);if(this.terres.length){const a=G_FORT.aRefaire;if(a){G_FORT.aRefaire=null;G_FORT.rasteriser(...a)}}L=L.filter(o=>!DEFENSES[o.k]?.terre);const B=L.filter(o=>DEFENSES[o.k]?.bat).sort((a,b)=>(a.h||0)-(b.h||0));for(const o of B)this.placer(o);const s=G_FORT.aRefaire;if(s&&L.some(o=>o.h&&!o.m)){G_FORT.aRefaire=null;G_FORT.rasteriser(...s)}for(const o of L)if(!DEFENSES[o.k]?.bat)this.placer(o)}
  present(o){return dedans(o.x,o.s)}
  placer(o){const D=DEFENSES[o.k];if(!D||o.m||!this.present(o))return false;if(D.terre){this.terrasserUn(o);return true}const x=o.x,z=o.s;if(D.allie){const r=G_ROBOTS.poster(o.k,x,z,o.a);if(r)r.ref=o;return !!r}if(D.bat){const l=G_FORT.batir(o.k,x,z,o.a,true,o.h||0);l.ref=o;return true}if(o.k==='mine'){for(const [a,b] of QUATRE)G_TOURS.poser('mine',{x:x+a,z:z+b,y:praticable(x+a,z+b)},0,o);return true}const y=o.h?max(sol(x,z),min(praticable(x,z),sol(x,z)+o.h+.3)):sol(x,z);return !!G_TOURS.poser(o.k,{x,y,z},o.a,o)}
  // Retire un ouvrage du monde, sans bruit ni debris
  oter(o){const D=DEFENSES[o.k];if(D.terre)this.oterTerre(o);else if(D.allie){for(const r of G_ROBOTS.L)if(r.ref===o){r.a=0;r.pv=0;r.ref=null}}else if(D.bat){const i=G_FORT.O.findIndex(l=>l.ref===o);if(i<0)return;const l=G_FORT.O[i];G_FORT.O.splice(i,1);for(const e of l.E)G_FORT.retirer(e);G_FORT.sale(l.x,l.z,7)}else if(o.k==='mine')G_TOURS.mines=G_TOURS.mines.filter(m=>m.ref!==o);else G_TOURS.L=G_TOURS.L.filter(t=>t.ref!==o)}
  // Etat reel d'un ouvrage, de 0 (a terre) a 1
  etat(o){const D=DEFENSES[o.k];if(D.terre)return 1;if(D.allie){const r=G_ROBOTS.L.find(r=>r.ref===o&&r.a);return r&&r.pv>0?r.pv/r.S.pv:0}if(D.bat){const l=G_FORT.O.find(l=>l.ref===o);if(l&&l.E.length<l.n)return 1;return l?l.E.reduce((s,e)=>s+(e.vif>e.n*.34?1:0),0)/l.n:0}if(o.k==='mine')return G_TOURS.mines.some(m=>m.ref===o)?1:0;const t=G_TOURS.L.find(t=>t.ref===o);return t?max(0,t.pv/t.d.pv):0}
  // Apres une victoire : ce qui tient encore est repare, le reste attend d'etre releve
  bilan(L){const r={tient:0,tombe:0};for(const o of L){if(o.m)continue;if(!this.present(o)||this.etat(o)>.34)r.tient++;else{o.m=1;r.tombe++}}return r}
  // Un ouvrage qui en portait un autre : ce qui reste en haut sans appui tombe avec lui
  orphelins(L){const R=[];for(const o of L)if(o.h&&!o.m&&!L.some(q=>q!==o&&!q.m&&q.k==='plancher'&&hypot(q.x-o.x,q.s-o.s)<4.3&&abs((q.h||0)+2.4-o.h)<.7))R.push(o);return R}
}
const QUATRE=[[-1.7,-1.7],[1.7,-1.7],[-1.7,1.7],[1.7,1.7]],LONG={mur:6,barricade:3,sacs:2.4};
let G_BASE=null;

// ===== 72-decor.js
// Le desert autour du camp : eboulis, buissons, arbres morts de l'oued, epaves, pylones et leurs cables, eoliennes, l'arche du defile, les ossements, les terriers.
const VS_ARBRE=GLSL_Q+`
in vec4 iA,iB,iC;in vec4 aX;out vec4 vC;out float vF;
#ifdef LOIN
in vec4 couleur,lueurS;out vec4 vCol;out float vLu;
#else
in vec2 uvT;out vec2 vUvT;
#endif
`,VP_ARBRE=`{vec3 p=position,n=normal;float fi=aX.y/255.;
#ifdef COUPE
if(aX.z>.5&&iC.x>.001){vec3 a=vec3(cos(iC.y),0.,-sin(iC.y));float c=cos(iC.x),s=sin(iC.x);vec3 o=vec3(0.,1.1,0.),q=p-o;p=o+q*c+cross(a,q)*s+a*dot(a,q)*(1.-c);n=n*c+cross(a,n)*s+a*dot(a,n)*(1.-c);}
#endif
vec3 w=tq(iB,p*iA.w)+iA.xyz;float t=temps*1.3+iA.x*.11+iA.z*.13,k=max(0.,p.y)*.055;w.xz+=vent*(sin(t)*.5+sin(t*2.7+p.y*.7)*.22)*k*k*(1.+2.*fi)*(iC.x>.02?0.:1.);w+=vec3(sin(temps*7.+p.x*9.),sin(temps*6.1+p.y*11.),sin(temps*6.7+p.z*8.))*.012*fi;gP=w;gN=normalize(tq(iB,n));vC=iC;vF=fi;
#ifdef LOIN
vCol=couleur;vLu=lueurS.x;
#else
vUvT=uvT;
#endif
}`,MATV=new Map();
function matArbre(m,loin){const c=m.nom+loin;if(MATV.has(c))return MATV.get(c);const al=!!m.alpha&&!loin,r=matiere({nom:'arbre'+m.nom.slice(0,3)+loin+al,double:al,ombre:al?'decoupe':true,def:{COUPE:1,TEINTE:/^touffe/.test(m.nom)?'vec3(.62,.60,.50)':'1.',...(loin?{LOIN:1}:{}),...(al?{DECOUPE:'if(texture(tA,vUvT).a<.45)discard;',TROUE:1,SEUIL:/^touffe/.test(m.nom)?'.62':'.5'}:{})},u:loin?{}:{tA:{value:m.tA},tB:{value:m.tB}},vs:VS_ARBRE,vp:VP_ARBRE,fs:GLSL_REL+GLSL_TEX+'in vec4 vC;in float vF;',
    fm:`
      #ifdef LOIN
      alb=pow(max(vCol.rgb,vec3(0.)),vec3(2.2));rug=.9;
      #else
      vec4 c1=texture(tA,vUvT),c2=texture(tB,vUvT);
      #ifdef TROUE
      if(c1.a<SEUIL)discard;
      #endif
      alb=pow(c1.rgb,vec3(2.2));ao=c2.b;rug=c2.a;NN=relTan(Ng,vMonde,vUvT,c2.rg);
      #endif
      alb*=(.78+.44*vC.w)*TEINTE;trans=vF*.9;alb=mix(alb,vec3(.012,.011,.010),vC.z*.95);trans*=1.-vC.z;F0=.03;rug*=1.-.35*pluie;`});MATV.set(c,r);return r}
class LotArbre extends LotBase{
  constructor(scene,ombres,nom,l,places,o={}){const m=M[nom],L=m.lods[min(l,m.lods.length-1)];super(L,places,12,['iA','iB','iC']);const r=matArbre(m,!!L.a.couleur);this.monter(scene,r.m,ombres,o.ombre===false?null:r.pro,o.casc??3)}
  ajoute(x,y,z,e,q,ch=0,an=0,br=0,gr=.5){if(this.k>=this.places&&!this.agrandir())return;const t=this.t,o=this.k++*12;t[o]=x;t[o+1]=y;t[o+2]=z;t[o+3]=e;t[o+4]=q.x;t[o+5]=q.y;t[o+6]=q.z;t[o+7]=q.w;t[o+8]=ch;t[o+9]=an;t[o+10]=br;t[o+11]=gr}
}
const PV_CIT=240;
class Decor{
  constructor(scene,ombres){
    this.scene=scene;this.lots={};this.roc=[];this.arb=[];this.fixes=[];this.mats=[];this.obj=[];this.bui=[];this.ter=[];const r=new Alea(4711),q=(ax,a)=>new T.Quaternion().setFromAxisAngle(ax,a),lot=(n,p,o)=>{if(!M[n]||this.lots[n])return;const f=o?.arbre?LotArbre:LotPiece;this.lots[n]=[0,1,2,3].filter(l=>l<M[n].lods.length).map(l=>new f(scene,ombres,n,l,p,{casc:l<2?3:2}))};this.lot=lot;
    const ouedP=[[196,-13],[160,-6],[132,14],[112,46],[84,82],[40,104],[-16,108],[-74,96],[-122,108],[-176,142],[-226,150]],dO=(x,z)=>{let b=1e9;for(let i=1;i<ouedP.length;i++)b=min(b,dSeg(x,z,ouedP[i-1],ouedP[i]));return b},paroi=(x,z)=>{const h=sol(x,z);let m=0;for(let a=0;a<8;a++)m=max(m,sol(x+cos(a*.785)*21,z+sin(a*.785)*21)-h);return m};
    // Eboulis au pied des parois, chaos rocheux isoles, quelques blocs seuls pour l'echelle. Rien a moins de quatre-vingts metres du puits
    for(let i=1;i<5;i++)lot('rocher_'+i,190);const T0=[1,2,4,7],CH=[[-124,-98,24],[104,-132,22],[-146,58,20],[70,152,22],[-52,-176,26],[146,104,20],[-188,-30,18]];for(let k=0,q0=0;k<2600&&q0<300;k++){const i=k<34?4:k<130?3:k<520?2:1,x=r.e(-250,250),z=r.e(-250,250),d=hypot(x,z),t=T0[i-1];if(d<82+t*2||dO(x,z)<5+t)continue;let c=0;for(const [a,b,R] of CH)c=max(c,1-hypot(x-a,z-b)/R);const w=(paroi(x,z)>15?.85:0)+max(0,c)*.9+.05;if(r.n()>w)continue;const n=normaleDe(H,x,z,T1,2);if(n.y<.72||!M['rocher_'+i])continue;q0++;const e=r.e(.75,1.3);this.roc.push({n:'rocher_'+i,x,y:sol(x,z)-t*e*.16,z,e,q:q(HAUT,r.e(0,TAU)).multiply(q(AXX,r.e(-.25,.25))),R:t*e*.7,g:r.n(),dur:i>1?[t*e*.42,t*e*.72]:null})}
    // Arbres morts : ils poussaient quand l'oued coulait
    lot('pin_mort',60,{arbre:1});if(M.pin_mort)for(let k=0;k<900&&this.arb.length<30;k++){const x=r.e(-235,170),z=r.e(-20,200),d=dO(x,z);if(d<6||d>19||hypot(x,z)<80||normaleDe(H,x,z,T1,2).y<.8||this.arb.some(a=>hypot(a.x-x,a.z-z)<8))continue;this.arb.push({n:'pin_mort',x,y:sol(x,z)-.12,z,e:r.e(.55,1.0),q:q(HAUT,r.e(0,TAU)),h:M.pin_mort.lods[0].haut||14,ch:0,v:0,an:0,br:0,g:r.n(),et:0})}
    // Buissons secs, par taches. Ils grandissent doucement avec l'approche au lieu d'apparaitre
    for(const n of ['buisson_1','buisson_2'])lot(n,260);if(M.buisson_1)for(let k=0;k<5200&&this.bui.length<620;k++){const x=r.e(-248,248),z=r.e(-248,248),d=hypot(x,z),o=dO(x,z);if(d<26||o<4.5)continue;const c=gn(x*.021+7,z*.021)+.35*gn(x*.09,z*.09)+(o<17?.5:0)-(d<70?.25:0);if(c<.20||normaleDe(H,x,z,T1,1.5).y<.86)continue;const n=normaleDe(H,x,z,T1,1);this.bui.push({n:r.n()<.62||!M.buisson_2?'buisson_1':'buisson_2',x,y:sol(x,z)-.04,z,e:r.e(.7,1.45),q:new T.Quaternion().setFromUnitVectors(HAUT,n).multiply(q(HAUT,r.e(0,TAU))),R:1,g:r.n(),pv:1})}
    // Ceux qui sont passes avant : epaves, et le vaisseau d'une autre caravane, a demi enfoui dans la plaine
    for(const [n,p] of [['blinde',12],['camion',12],['conteneur_',2],['pylone',14],['souche_1',30],['transport',2],['arche',1],['aiguille_1',6],['aiguille_2',4],['ossements',1],['terrier',12],['borne',26]])lot(n,p);const ep=(n,x,z,a,ro=0)=>{if(M[n])this.obj.push({n,x,y:sol(x,z)-.05,z,q:q(HAUT,a).multiply(q(AXZ,ro)),R:5,g:r.n(),pv:1e9})};for(const [n,x,z,a,ro] of [['blinde',-104,-52,2.3,.1],['camion',-86,64,.7,.06],['blinde',112,-86,.2,.14],['camion',94,118,1.9],['blinde',-34,-138,4.1,-.1],['camion',52,-118,2.8,-.12],['blinde',-168,-108,5.2],['camion',-142,120,3.6,.05],['blinde',122,34,.4,.1],['camion',20,164,4.4,-.08],['camion',47,-43,2.2,.05],['blinde',-57,40,.9,-.08],['camion',62,57,4.0,.07],['blinde',-66,-37,3.3,.1],['camion',27,79,1.2,-.06],['camion',-24,-83,5.4,.09]])ep(n,x,z,a,ro);
    const fixe=(n,x,z,a,o={})=>{if(!M[n])return;const f={n,x,y:sol(x,z)+(o.dy||0),z,e:o.e||1,q:q(HAUT,a).multiply(q(AXX,o.tx||0)).multiply(q(AXZ,o.tz||0)),R:o.R||10,g:r.n(),cyl:o.cyl};this.fixes.push(f);return f};
    fixe('transport',-338,452,2.35,{dy:-7,tx:.10,tz:.42,R:48});fixe('arche',178,-13,PI/2,{dy:-1.5,R:32,cyl:[[-21,0,7,22],[21,0,7,22]]});fixe('ossements',-142,-62,.75,{dy:-.4,R:26,cyl:[[0,3,5.5,5.5],[0,10,6.5,6.5],[0,15.5,6,4.8]]});for(const [n,x,z,a,e] of [['aiguille_2',131,-66,.4,1],['aiguille_1',140,60,2.1,1.1],['aiguille_1',119,-88,4,.8],['aiguille_2',-206,-168,1.2,1.1],['aiguille_1',-190,-150,3,.9],['aiguille_1',134,196,5,1]])fixe(n,x,z,a,{e,dy:-.6,R:n==='aiguille_2'?14:9,cyl:[[0,0,n==='aiguille_2'?3.4:2.2,n==='aiguille_2'?20:11]]});
    // Les bornes de la piste : elles menent au camp
    const pi_=[[-226,206],[-190,178],[-150,126],[-118,92],[-92,70],[-68,51],[-46,34]];pi_.forEach(([x,z],i)=>{const s=i&1?1:-1;fixe('borne',x+s*3.4*.62,z+s*3.4*.78,r.e(0,TAU),{R:2})});
    // Une ligne electrique traverse la plaine et passe les montagnes : elle donne l'echelle
    if(M.pylone){const L=[[-1180,-470],[-940,-404],[-700,-352],[-462,-322],[-226,-306],[12,-308],[250,-314],[486,-336],[722,-300],[950,-214],[1160,-92]],P=[];L.forEach(([x,z],i)=>{const a=L[max(0,i-1)],b=L[min(L.length-1,i+1)],an=atan2(b[0]-a[0],b[1]-a[1]),o={n:'pylone',x,y:sol(x,z)-.3,z,q:q(HAUT,an),R:26,g:r.n()};this.fixes.push(o);P.push(o)});const V=[],I=[],LC=[],cab=(m,a,b)=>{const n=14;LC.push({m,p:a,q:b,i:V.length/9});for(let i=0;i<=n;i++){const c=V.length/3;for(let u=0;u<9;u++)V.push(0);if(i)for(let k=0;k<3;k++){const l=(k+1)%3;I.push(c-3+k,c+k,c+l,c-3+k,c+l,c-3+l)}}};for(let i=1;i<P.length;i++)for(let k=1;k<=6;k++){const f='fil_'+k,m=M.pylone.points?.[f];if(!m||i===6&&k>3)continue;cab(m.clone(),P[i-1],P[i])}
      if(V.length){const g=new T.BufferGeometry();g.setAttribute('position',new T.Float32BufferAttribute(V,3));g.setIndex(I);g.attributes.position.setUsage(T.DynamicDrawUsage);this.cab={g,L:LC};this.hPyl=M.pylone.lods[0].haut||58;const mc=matiere({nom:'cable',ombre:false,vp:'gP=position;gN=vec3(0.,1.,0.);',fm:'alb=vec3(.035,.034,.033);rug=.6;met=.4;'}),e=new T.Mesh(g,mc.m);e.frustumCulled=false;scene.add(e)}}
    // Trois eoliennes, chacune son histoire : la moderne qui tourne rond, l'aieule de ranch qui tourne vite et de travers, et celle qui s'est arretee, une pale couchee a son pied
    // modele, x, z, cap du mat, hauteur, puis ce qui arrete le joueur : [x, z, rayon, hauteur]
    this.le={};this.eol=[['eolienne',-292,-258,.85,92,[[0,0,2.6,12],[0,0,5.2,.3]]],['eolienne_ranch',-216,62,1.9,47,[[5.4,5.4,.7,12],[-5.4,5.4,.7,12],[5.4,-5.4,.7,12],[-5.4,-5.4,.7,12],[-10.8,1.5,3.9,3]]],['eolienne_morte',74,212,2.75,92,[[0,0,2.6,12],...[0,1,2,3,4,5,6,7,8].map(k=>[13.5,-3.6+k*4,1.5-k*.07,1.5-k*.12])]]].filter(([n])=>M[n]?.os).map(([n,x,z,a,H,cyl],i)=>{const e={n,x,z,y:sol(x,z)-.1,H,a,q:q(HAUT,a),an:i*1.7,w:0,P:new Pose(n)};e.sol={n:'_eolienne',x,y:e.y,z,e:1,q:e.q.clone(),R:9,g:.5,cyl};this.fixes.push(e.sol);this.le[n]=[0,1,2,3].filter(l=>l<M[n].lods.length).map(l=>new LotActeur(scene,ombres,n,l,2,'tour',l<2?{}:{ombre:false}));
      // La pale couchee epouse le terrain : on cale ses deux bouts
      const k=e.P.o.i.pale;if(k!==undefined){const p=e.P.o.p[k],h=t=>{T1.set(p.x,0,p.z+t).applyQuaternion(e.q);return sol(x+T1.x,z+T1.z)-e.y},y0=h(1),y1=h(43);e.pal=[y0-.12,-atan2(y1-y0,42)]}return e})
    // Mats-reperes : deux rangs sur chaque piste, une lampe chacun. Ils tombent quand la masse passe
    for(const v of NV)for(const d of [96,168]){const P=VOIES[v].p[95],l=hypot(P[0],P[1]),ux=P[0]/l,uz=P[1]/l;for(const s of [-1,1]){const x=ux*d-uz*s*(9+d*.05)+r.e(-2,2),z=uz*d+ux*s*(9+d*.05)+r.e(-2,2);if(normaleDe(H,x,z,T1,2).y>.8)this.mats.push({x,z,ch:0,v:0,an:0,d})}}
    const g=new T.CylinderGeometry(.045,.07,1,8,1);g.translate(0,.5,0);const mm=matiere({nom:'mat',vs:GLSL_Q+'in vec4 iA,iB;out float vH;',vp:'vH=position.y*iA.w;vec3 p=position;p.y*=iA.w;gP=tq(iB,p)+iA.xyz;gN=normalize(tq(iB,normal));',fs:'in float vH;',fm:'float b=step(.5,fract(vH*.5));alb=mix(vec3(.62,.58,.50),vec3(.12,.24,.27),b);rug=.6;met=.1;'});this.lm=new LotBase({index:g.index,a:{position:g.attributes.position,normal:g.attributes.normal}},40,8,['iA','iB']);this.lm.monter(scene,mm.m,ombres,mm.pro,3);
    // Tourbillons de poussiere qui traversent la plaine
    this.trb=[[-160,120],[90,210],[-60,-190],[-420,200],[210,480]].map(([x,z],i)=>({x,z,a:i*1.3,t:i*7}));
    this.projecteur(scene);this.solides();this.reinit();
  }
  // Rochers, wagons et epaves deviennent praticables pour l'Essaim et bloquent le joueur
  solides(){this.S=[];for(const o of this.roc)if(o.dur)this.S.push({x:o.x,z:o.z,r:o.dur[0],h:o.dur[1],y:o.y,ro:1,o});for(const o of this.fixes)for(const [u,v,r,h] of o.cyl||[]){const d=T1.set(u,0,v).multiplyScalar(o.e).applyQuaternion(o.q);this.S.push({x:o.x+d.x,z:o.z+d.z,r:r*o.e,h:h*o.e,y:o.y,o})}for(const o of this.obj){const l=o.n==='wagon'||o.n==='citerne'?6:3.6,h=o.n==='wagon'?3.9:o.n==='citerne'?3.8:2.4,d=T1.set(0,0,1).applyQuaternion(o.q);for(let k=-l+1.4;k<=l-1.3;k+=2)this.S.push({x:o.x+d.x*k,z:o.z+d.z*k,r:1.5,h,y:o.y+d.y*k,o,k})}}
  poserSur(){for(const s of this.S){if(s.o?.parti||s.o?.vol)continue;const i0=floor((s.x-s.r-MX)*2),i1=ceil((s.x+s.r-MX)*2),j0=floor((s.z-s.r-MX)*2),j1=ceil((s.z+s.r-MX)*2);for(let j=j0;j<=j1;j++)for(let i=i0;i<=i1;i++){if(i<1||j<1||i>=MN-1||j>=MN-1)continue;const d=hypot(MX+(i+.5)*MP-s.x,MX+(j+.5)*MP-s.z)/s.r;if(d>1)continue;const y=s.y+(s.ro?s.h*(1-d*d*.75):s.h),k=i+j*MN;if(y>HS[k])HS[k]=y}}}
  reinit(){for(const a of this.arb){a.ch=0;a.v=0;a.et=0;a.br=0}for(const m of this.mats){m.ch=0;m.v=0;m.et=0;m.y=sol(m.x,m.z)}for(const o of this.obj){o.parti=0;o.pv=o.n==='citerne'?PV_CIT:1e9;o.br=0}for(const f of this.fixes)if(f.y0!==undefined){f.y=f.y0;f.q.copy(f.q0);f.parti=0}this.ter.length=0;for(const b of this.bui)b.pv=1;this.casseNeuf();this.poserSur();passages();this.hx=1e9}
  /*
  etat(){return {a:this.arb.map(a=>[a.et,a.ch,a.an,a.br]),m:this.mats.map(m=>[m.et,m.ch,m.an]),o:this.obj.map(o=>[o.parti,o.pv]),p:this.partis}}
  remettre(e){if(!e)return;e.a.forEach(([t,c,n,b],i)=>Object.assign(this.arb[i],{et:t===1?2:t,ch:t?1.52:c,an:n,br:b}));e.m.forEach(([t,c,n],i)=>Object.assign(this.mats[i],{et:t===1?2:t,ch:t?1.5:c,an:n}));e.o.forEach(([p,v],i)=>{Object.assign(this.obj[i],{parti:p,pv:v});if(p)this.casserVoie(this.obj[i])});this.partis=e.p;G_FORT.rasteriser(-60,70,-30,64)}
  */
  // Repousse le joueur ; renvoie la hauteur sur laquelle il peut poser le pied
  contact(p,r,h,marche,sup,lui){for(const s of this.S){if(s.o?.parti||s.o?.vol||lui&&!s.ro&&s.o?.n!=='_eolienne')continue;const dx=p.x-s.x,dz=p.z-s.z,R=s.r*(lui&&s.ro?1.2:.95)+r;if(abs(dx)>R||abs(dz)>R)continue;const d=hypot(dx,dz);if(d>R)continue;const t=s.y+(s.ro?s.h*(1-min(1,d/s.r)**2*.75):s.h);if(t<=p.y+marche){if(d<s.r)sup=max(sup,t);continue}if(p.y>t)continue;const l=d||.1;p.x=s.x+dx/l*R;p.z=s.z+dz/l*R}return sup}
  rayon(a,d,b){let m=b;for(const s of this.S){if(s.o?.parti||s.o?.vol)continue;const R=s.ro?s.r*1.12:1.62,k=R/(s.ro?s.h:s.h*.56),X=a.x-s.x,Z=a.z-s.z,Y=(a.y-(s.ro?s.y:s.y+s.h*.5))*k,dy=d.y*k,A=d.x*d.x+dy*dy+d.z*d.z,B=X*d.x+Y*dy+Z*d.z,C=X*X+Y*Y+Z*Z-R*R,D=B*B-A*C;if(D<0||C<0||B>0)continue;const t=(-B-sqrt(D))/A;if(t<m){m=t;this.vise=s}}return m}
  zone(x,y,z,R,D){
    this.zoneCasse(x,y,z,R,D);
    for(const a of this.arb){if(a.et)continue;const d=hypot(a.x-x,a.z-z);if(d<R*1.05&&y<a.y+a.h){a.et=1;a.an=atan2(a.x-x,a.z-z)+autour0(.3);a.v=.3+1.2*(1-d/R);a.br=max(a.br,d<R*.6?.8:.25);G_SON?.a('arbre_tombe',a.x,a.y+4,a.z,1);for(let i=0;i<9;i++)G_FX.p(DEBRIS,a.x,a.y+1.2,a.z,autour0(7),hasard(3,10),autour0(7),1.4,hasard(.1,.35),.08,.24,.17,.10,1,.15,20,0,1)}}
    for(const o of this.obj)if(o.n==='citerne'&&!o.parti&&hypot(o.x-x,o.z-z)<R+5&&y<o.y+4.5+R){o.pv-=D;if(o.pv<=0)this.exploser(o)}for(const m of this.mats)if(!m.et&&hypot(m.x-x,m.z-z)<R&&y<sol(m.x,m.z)+11+R*.5){m.et=1;m.an=atan2(m.x-x,m.z-z);m.v=2}
  }
  // Balles et feu entament une citerne : elle fuit, elle brule, elle part
  percer(o,D,x,y,z,d){if(o.n!=='citerne'){if(!o.parti)this.heurter(o,D*.5,x-d.x,z-d.z,0);return}if(o.parti)return;o.pv-=D;for(let i=0;i<2;i++)G_FX.p(FEU,x,y,z,-d.x*hasard(2,7)+autour0(1.5),hasard(.5,3),-d.z*hasard(2,7)+autour0(1.5),hasard(.25,.6),.12,hasard(.4,.9),2.6,1,.2,.9,1.5,-2);if(o.pv<PV_CIT*.55&&!o.br){o.br=1;G_SON?.a('impact_metal',o.x,o.y+2,o.z,1.2,.6)}if(o.pv<=0)this.exploser(o)}
  chauffer(x,z,R,D){for(const o of this.obj)if(o.n==='citerne'&&!o.parti&&hypot(o.x-x,o.z-z)<R+3){o.pv-=D;if(o.pv<=0)this.exploser(o)}}
  // La voie saute avec la citerne : troncon arrache au centre, rails voisins tordus vers le cratere
  casserVoie(o){for(const f of this.fixes){if(f.n!=='rail')continue;const d=f.x-o.x,k=abs(d);if(k>10.5)continue;if(f.y0===undefined){f.y0=f.y;f.q0=f.q.clone()}if(k<4.2){f.parti=1;continue}const b=1-(k-4.2)/6.3,s=d>0?1:-1;f.y=f.y0-.55*b;f.q.copy(f.q0).multiply(QA.setFromAxisAngle(AXX,-s*.16*b)).multiply(QA.setFromAxisAngle(AXZ,s*.10*b))}}
  exploser(o){if(o.parti)return;o.parti=1;apres(.12,()=>{this.casserVoie(o);for(let i=0;i<13;i++){const t=i<8,a=random()*TAU,v=hasard(5,17);G_DEBRIS.ajoute(t?'tole_1':'poutrelle',-1,[0,0,0],t?[.8,.05,.5]:[1.2,.4,.21],o.x+autour0(3.5),o.y+hasard(1.2,3.4),o.z+autour0(1),QA.setFromAxisAngle(T1.set(autour0(1),autour0(1),autour0(1)).normalize(),random()*6).clone(),cos(a)*v,hasard(9,22),sin(a)*v,.95)}G_ARMES.explosion(o.x,o.y+2,o.z,15,520,{fort:.2});for(let i=0;i<9;i++)G_ARMES.enflammer(o.x+autour0(11),o.z+autour0(8),3,9);G_FORT.sale(o.x,o.z,9)})}
  // Un terrier s'ouvre : la bouche sort du sol
  terrier(x,z,a){if(!M.terrier)return;const o={n:'terrier',x,y:sol(x,z)-1.9,y1:sol(x,z)+.16,z,e:hasard(.85,1.15),q:new T.Quaternion().setFromAxisAngle(HAUT,a),R:5,g:random(),t:0};this.ter.push(o);if(this.ter.length>12)this.ter.shift();return o}
  // ---------- Le projecteur du phare : il balaie la vallee la nuit, et se fixe sur la masse la plus menacante
  projecteur(scene){this.pj=new T.SpotLight(0xfff0d2,0,420,.072,.75,.28);scene.add(this.pj,this.pj.target);this.pa=PI;this.pt=0;this.pd=95}
  eclairer(dt){const nu=U.nuit.value,e3=G_BASE.etat_===4?G_FORT.haut:null,vif=e3&&e3.vif>e3.n*.45,F=G_R.vo.u.fvP.value,L=this.pj,y=Y0+13.9;this.pi=(this.pi||0)+((nu>.2&&vif?nu:0)-(this.pi||0))*vers(1.2,dt);if(this.pi<.02){L.intensity=0;F.w=0;return}
    this.pt+=dt;this.pc=(this.pc||0)-dt;if(this.pc<0){this.pc=1.6;let m=null,b=0;for(const c of COHORTES)if(c&&!c.libre&&c.n>7&&c.k!==undefined){const d=hypot(c.cx,c.cz);if(d<34||d>250)continue;const s=c.n/(30+d);if(s>b){b=s;m=c}}if(GEANTS[1]?.vif)m={cx:GEANTS[1].p.x,cz:GEANTS[1].p.z};this.cib=m}
    let a,d;if(this.cib&&G_P.etat!=='titre'){a=atan2(this.cib.cx+5*sin(this.pt*.8),this.cib.cz);d=lim(hypot(this.cib.cx,this.cib.cz),40,240)}else{a=PI+sin(this.pt*.24)*1.35;d=95+35*sin(this.pt*.17)}
    this.pa=angle(this.pa+lim(angle(a-this.pa),-.42*dt,.42*dt));this.pd+=(d-this.pd)*vers(.8,dt);const x=sin(this.pa)*this.pd,z=cos(this.pa)*this.pd;L.position.set(sin(this.pa)*1.3,y,cos(this.pa)*1.3);L.target.position.set(x,sol(x,z)+1,z);L.target.updateMatrixWorld();L.intensity=34*this.pi;T1.copy(L.target.position).sub(L.position).normalize();const D=G_R.vo.u.fvD.value;F.set(L.position.x,L.position.y,L.position.z,.115*this.pi);D.set(T1.x,T1.y,T1.z,.060);G_FX.p(HALO,L.position.x,L.position.y,L.position.z,0,0,0,.05,3.4,3,1.6*this.pi,1.4*this.pi,1.1*this.pi,1)}
  maj(dt){
    this.majCasse(dt);
    for(const a of this.arb){if(a.et!==1)continue;a.v+=dt*(.35+1.9*sin(min(PI/2,a.ch+.08)));a.ch+=a.v*dt;const s=1.52;if(a.ch>=s){a.ch=s;a.et=2;const x=a.x+sin(a.an)*a.h*a.e*.55,z=a.z+cos(a.an)*a.h*a.e*.55,y=sol(x,z);G_FX.poussiere(x,y,z,7,16,1.5);G_SON?.a('chute_corps',x,y,z,1.4);G_FX.sec=max(G_FX.sec,.3/(1+hypot(x-G_J.p.x,z-G_J.p.z)*.05));G_ESSAIM.zone(x,y,z,3.2,120,{brule:false,sansSouffle:1})}}
    this.tm=(this.tm||0)-dt;if(this.tm<0){this.tm=.2;for(const m of this.mats)if(!m.et){let n=0;G_ESSAIM.autour(m.x,m.z,2.2,()=>n++);if(n>1){m.et=1;m.an=random()*TAU;m.v=1.5;G_SON?.a('impact_metal',m.x,sol(m.x,m.z)+3,m.z,1.2)}}for(const a of this.arb)if(!a.et&&random()<.04){let n=0;G_ESSAIM.autour(a.x,a.z,2,i=>n+=fEsp[i]===1?6:1);if(n>7&&random()<.35){a.et=1;a.an=random()*TAU;a.v=.4;G_SON?.a('arbre_tombe',a.x,a.y,a.z,.8)}}}
    for(const m of this.mats)if(m.et===1){m.v+=dt*3.4*sin(m.ch+.12);m.ch=min(1.5,m.ch+m.v*dt);if(m.ch>=1.5)m.et=2}
    for(const o of this.ter)if(o.t<1){o.t=min(1,o.t+dt*.7);o.y=mix(o.y1-1.8,o.y1,doux(o.t))}
    // Tourbillons : une colonne qui penche et qui avance avec le vent
    for(const w of this.trb){w.t+=dt;w.a+=dt*(.25+.2*sin(w.t*.13));const v=normaliserVent();w.x+=(v[0]*5+cos(w.a)*3)*dt;w.z+=(v[1]*5+sin(w.a)*3)*dt;if(hypot(w.x,w.z)>680||hypot(w.x,w.z)<70){const a=atan2(-v[1],-v[0])+autour0(.9),R=hasard(260,520);w.x=cos(a)*R;w.z=sin(a)*R}const f=(.5+.5*sin(w.t*.21))*(1-U.pluie.value);if(f>.12)for(let n=dt*26*f;random()<n;n--){const h=random()**1.6*34,a=w.t*5+h*.35+random()*1.2,r=1.2+h*.13;G_FX.p(FUMEE,w.x+cos(a)*r+h*v[0]*.18,sol(w.x,w.z)+.4+h,w.z+sin(a)*r+h*v[1]*.18,-sin(a)*(5+r),hasard(1.5,4.5),cos(a)*(5+r),hasard(1.2,2.4),1.2+h*.05,2.6+h*.12,.56,.42,.28,.16*f,.4,-.05)}}
    this.eclairer(dt);
    // Au loin, ce qui reste des autres caravanes
    this.fm=(this.fm||0)-dt;if(this.fm<0){this.fm=.9;for(const [x,z,h] of [[-1150,1450,6],[640,1900,6],[-2050,420,10]]){const y=sol(x,z)+h;G_FX.p(FUMEE,x+autour0(20),y,z+autour0(20),14+autour0(5),hasard(16,26),5+autour0(5),hasard(22,30),26,hasard(120,190),.055,.05,.048,.62,.03,-.1);if(U.nuit.value>.4)G_FX.p(HALO,x,y,z,0,0,0,1.4,70,60,1.3,.42,.10,U.nuit.value)}}
  }
  dessiner(cam,fr){
    // Les niveaux 2 et 3 du train et des epaves sont trop abimes : ils s'arretent au niveau 1
    const PROCHE={citerne:1,wagon:1,blinde:1,camion:1},c=cam.position,b=G_ESSAIM.bo,L=this.lots;for(const k in L)for(const l of L[k])l.debut();const niv=(n,d,s)=>{const l=L[n];return l[min(l.length-1,PROCHE[n]??3,d<s?0:d<s*3.2?1:d<s*9?2:3)]},pose=(o,s=30)=>{if(!L[o.n])return;const d=hypot(o.x-c.x,o.y-c.y,o.z-c.z);b.center.set(o.x,o.y+o.R*.4,o.z);b.radius=o.R*1.2;if(d>70&&!fr.intersectsSphere(b))return;niv(o.n,d,s+o.R*1.4).ajoute(o.x,o.y,o.z,o.e||1,o.q.x,o.q.y,o.q.z,o.q.w,16777215,0,o.g,-1,0,0,0,1)};
    for(const o of this.roc)if(!o.parti)pose(o,24);for(const o of this.fixes)if(!o.parti)pose(o);for(const o of this.ter)pose(o,26);for(const o of this.bui){if(!o.pv)continue;const d=hypot(o.x-c.x,o.z-c.z);if(d>205)continue;const e=o.e;o.e*=1-rampe(d,140,205);if(o.e>.03)pose(o,9);o.e=e}for(const o of this.obj)if(!o.parti)pose(o,28);
    for(const a of this.arb){const d=hypot(a.x-c.x,a.y-c.y,a.z-c.z);b.center.set(a.x,a.y+a.h*.5,a.z);b.radius=a.h*1.1;if(d>60&&!fr.intersectsSphere(b))continue;niv(a.n,d,40).ajoute(a.x,a.y,a.z,a.e,a.q,a.ch,a.an-2*atan2(a.q.y,a.q.w),a.br,a.g)}
    this.lm.debut();const nu=U.nuit.value;for(const m of this.mats){const y=sol(m.x,m.z)-.3,o=this.lm.k++*8,t=this.lm.t;QA.setFromAxisAngle(T1.set(cos(m.an),0,-sin(m.an)),m.ch);t[o]=m.x;t[o+1]=y;t[o+2]=m.z;t[o+3]=4.4;t[o+4]=QA.x;t[o+5]=QA.y;t[o+6]=QA.z;t[o+7]=QA.w;if(!m.et){const f=.55+.45*sin(U.temps.value*2.2+m.d);G_FX.p(HALO,m.x,y+4.55,m.z,0,0,0,.05,.4+1.2*nu,.4,(.75-.25*nu)*f,(.42-.14*nu)*f,.14*f,.35+.65*nu)}}this.lm.fin();
    // Les nacelles cherchent le vent lentement, les rotors prennent leur elan, et chacune a son allure
    {const t=U.temps.value,dt=lim(t-(this.tEo??t),0,.1),v=normaliserVent(),face=atan2(-v[0],-v[1]),sa=1+.35*U.sab.value;this.tEo=t;for(const n in this.le)for(const l of this.le[n])l.debut();
      for(const e of this.eol){const ra=e.n==='eolienne_ranch',mo=e.n==='eolienne_morte',but=e.et||mo?0:ra?2.7*sa*(1+.26*sin(t*.23)+.12*sin(t*.71)):1.22*sa*(1+.10*sin(t*.07));e.w+=(but-e.w)*vers(ra?.22:.075,dt);e.an=(e.an+e.w*dt)%TAU;e.cap??=face+(ra?.12:0);if(!mo&&!e.et)e.cap=angle(e.cap+lim(angle(face+(ra?.12:0)-e.cap),-.035*dt,.035*dt));
        const d=hypot(e.x-c.x,e.z-c.z);b.center.set(e.x,e.y+e.H*.62,e.z);b.radius=e.H*.95;if(!fr.intersectsSphere(b))continue;const P=e.P.repos();
        if(mo){P.tourne('nacelle',0,1.2,0);P.tourne('rotor',-.087,0,.018*sin(t*.31)+.009*sin(t*.83));const k=P.o.i.pale;P.d[k].y=e.pal[0];P.tourne('pale',e.pal[1]);if(e.et){QA.copy(e.q).invert().multiply(e.q0);P.l[k].premultiply(QA);T1.copy(P.o.p[k]).add(P.d[k]).applyQuaternion(QA);P.d[k].copy(T1).sub(P.o.p[k])}}
        else if(ra){P.tourne('nacelle',0,e.cap-e.a+.045*sin(t*1.9),0);P.tourne('rotor',.032*sin(e.an),.032*cos(e.an),e.an)}else{P.tourne('nacelle',0,e.cap-e.a,0);P.tourne('rotor',-.087,0,-e.an)}
        P.calcul().ecrire();const L=this.le[e.n],k=ra?1:1.6;L[min(L.length-1,d<150*k?0:d<420*k?1:d<900*k?2:3)].ajoute(e.x,e.y,e.z,1,e.q,P.ligne,1,0,0)}for(const n in this.le)for(const l of this.le[n])l.fin()}
    for(const k in L)for(const l of L[k])l.fin();
  }
}
const VT_=[1,0],normaliserVent=()=>{const v=U.vent.value,l=hypot(v.x,v.y)||1;VT_[0]=v.x/l;VT_[1]=v.y/l;return VT_};
const dSeg=(x,z,a,b)=>{const u=b[0]-a[0],v=b[1]-a[1],t=lim(((x-a[0])*u+(z-a[1])*v)/(u*u+v*v),0,1);return hypot(x-a[0]-u*t,z-a[1]-v*t)},HS2=[0,0,0,0],hs2=(a,b)=>{let h=Math.imul(a,374761393)^Math.imul(b,668265263);for(let i=0;i<4;i++){h=Math.imul(h^h>>>13,1274126177);HS2[i]=((h^h>>>16)>>>0)/4294967296}return HS2};

// ===== 73-casse.js
// Le decor casse : rochers qui eclatent, epaves projetees, pylones et eoliennes qui tombent avec leurs cables.
// Tout reste ou c'est tombe jusqu'a la fin de la garde, et le relief praticable suit.
const PV_ROC=[0,130,420,1200,2800],PV_EPAVE={blinde:2100,camion:1300,conteneur_:1500,souche_1:200},DIM={blinde:[2.7,2.3],camion:[2.4,2.6],conteneur_:[2.4,2.6]};
Object.assign(Decor.prototype,{
  // ---------- Remise en etat, au debut de chaque garde
  casseNeuf(){
    this.roc.length=this.nRoc??=this.roc.length;this.vols=[];this.chutes=[];for(const o of this.roc){o.parti=0;o.pv=PV_ROC[+o.n.slice(-1)]*o.e*o.e}
    for(const o of this.obj){if(!o.p0)o.p0=[o.x,o.y,o.z,o.q.clone()];else{o.x=o.p0[0];o.y=o.p0[1];o.z=o.p0[2];o.q.copy(o.p0[3])}o.parti=0;o.ro=0;o.vol=0;o.pv=PV_EPAVE[o.n]||1e9;this.caler(o)}
    for(const f of this.fixes)if(f.n==='pylone'){if(!f.p0)f.p0=f.q.clone();f.q.copy(f.p0);f.et=0;f.ch=0;f.v=0;f.pv=1500}for(const e of this.eol||[]){e.q0??=e.q.clone();e.q.copy(e.q0);e.et=0;e.ch=0;e.v=0;e.pv=2600;if(e.sol)e.sol.parti=0}this.tendre()},
  // Les disques qui bloquent le joueur et portent l'Essaim suivent l'epave
  caler(o){const d=T1.set(0,0,1).applyQuaternion(o.q),D=DIM[o.n],co=abs(sin(o.ro||0))>.5;for(const s of this.S||[])if(s.o===o&&s.k!==undefined){s.x=o.x+d.x*s.k;s.z=o.z+d.z*s.k;s.y=sol(o.x,o.z)+d.y*s.k;if(D)s.h=co?D[0]:D[1]}},
  // ---------- Un coup : balles, souffles, colosses
  heurter(o,D,x,z,R){
    if(o.parti)return;o.pv-=D;const dx=o.x-x,dz=o.z-z,l=hypot(dx,dz)||1;
    if(/^rocher/.test(o.n)){if(o.pv<=0)this.eclater(o,dx/l,dz/l,min(1.6,D/500));return}
    if(o.pv<=0&&PV_EPAVE[o.n]){this.demolir(o);return}const f=min(1.5,D/520)*(1-.6*min(1,l/(R+3)));if(R&&f>.22&&!o.vol&&DIM[o.n])this.projeter(o,dx/l,dz/l,f)},
  eclater(o,ux,uz,f){
    o.parti=1;const n=+o.n.slice(-1),R=o.R;G_SON?.a('rocher_casse',o.x,o.y+R*.5,o.z,.7+n*.35);G_FX.poussiere(o.x,o.y+R*.3,o.z,R*1.6,8+n*5,1.4);G_FORT.sale(o.x,o.z,R+2);
    const k=n<2?3:n===2?5:n===3?8:11;for(let i=0;i<k;i++){const a=random()*TAU,v=hasard(3,9)*(.7+f*.5),g=M['rocher_eclat_1']?'rocher_eclat_'+(1+floor(random()*4)):'rocher_1',t=(M['rocher_eclat_1']?1:.55)*R*hasard(.20,.46)*(i<2?1.35:1),c={n:g,x:o.x+cos(a)*R*.45,y:o.y+R*hasard(.2,.8),z:o.z+sin(a)*R*.45,e:t,q:new T.Quaternion().setFromAxisAngle(T1.set(autour0(1),autour0(1),autour0(1)).normalize(),random()*6),R:t*.8,g:random(),pv:90,dur:null};if(this.roc.length>this.nRoc+150){const j=this.roc.findIndex((q,m)=>m>=this.nRoc&&!q.vol);if(j>=0)this.roc.splice(j,1);else break}this.roc.push(c);c.vol=1;this.vols.push({o:c,vx:cos(a)*v+ux*6*f,vy:hasard(4,12)*(.6+f*.4),vz:sin(a)*v+uz*6*f,ax:new V3(autour0(1),autour0(1),autour0(1)).normalize(),w:hasard(3,9),r:t*.22,n:0})}
    G_ESSAIM.zone(o.x,o.y,o.z,R*1.5,90*n,{brule:false,geants:false,sansSouffle:1,pousse:6})},
  // L'epave decolle, roule sur elle-meme et retombe a plat, sur le flanc ou sur le toit
  projeter(o,ux,uz,f){
    const vy=5+8*f,k=f>.95?hasard(0,1)<.5?2:3:f>.5?2:1,d=T1.set(0,0,1).applyQuaternion(o.q),cote=ux*d.z-uz*d.x>0?-1:1,r0=o.ro||0,g=20,X=o.x+ux*vy*.55*f,Z=o.z+uz*vy*.55*f;o.vol=1;G_SON?.a('metal_plie',o.x,o.y+1,o.z,1.1);G_FORT.sale(o.x,o.z,7);
    this.vols.push({ep:1,o,t:0,T:2*vy/g,vy,x0:o.x,z0:o.z,y0:o.y,x1:X,z1:Z,r0,r1:r0+cote*k*PI/2,b:(o.p0?.[3]||o.q).clone(),g})},
  demolir(o){o.parti=1;const y=o.y+1.2;G_FORT.sale(o.x,o.z,7);apres(.06,()=>{for(let i=0;i<9;i++){const t=i<6,a=random()*TAU,v=hasard(4,12);G_DEBRIS.ajoute(t?i&1?'tole_1':'tole_2':'poutrelle',-1,[0,0,0],t?[.8,.05,.5]:[1.2,.2,.2],o.x+autour0(1.5),y+hasard(0,1.6),o.z+autour0(1.5),QA.setFromAxisAngle(T1.set(autour0(1),autour0(1),autour0(1)).normalize(),random()*6).clone(),cos(a)*v,hasard(6,15),sin(a)*v,.9)}G_ARMES.explosion(o.x,y,o.z,6.5,260,{sansFort:0});G_ARMES.enflammer(o.x,o.z,2.6,7);G_SON?.a('metal_plie',o.x,y,o.z,1.3,.8)})},
  // Un grand mat commence a tomber, dans la direction du choc
  abattre(f,an){if(f.et)return;f.et=1;if(f.sol)f.sol.parti=1;f.an=an;f.ch=.02;f.v=.02;this.chutes.push(f);const py=f.n==='pylone';G_SON?.a(py?'metal_plie':'eolienne_tombe',mix(f.x,G_J.p.x,.35),f.y+14,mix(f.z,G_J.p.z,.35),2.4,py?.72:1,4);if(py&&this.cab)G_SON?.a('cable_rompt',mix(f.x,G_J.p.x,.35),f.y+30,mix(f.z,G_J.p.z,.35),2.2,1,4)},
  zoneCasse(x,y,z,R,D){
    for(const o of this.roc){if(o.parti||o.vol)continue;const d=hypot(o.x-x,o.z-z)-o.R*.7;if(d<R&&y<o.y+o.R*1.6+R*.6)this.heurter(o,D*(1-.5*max(0,d)/R),x,z,R)}
    for(const o of this.obj){if(o.parti||o.vol||o.n==='citerne'||o.pv>1e8)continue;const d=hypot(o.x-x,o.z-z)-2.4;if(d<R&&y<o.y+3+R*.6)this.heurter(o,D*(1-.5*max(0,d)/R),x,z,R)}
    if(D>=150){for(const f of this.fixes)if(f.n==='pylone'&&!f.et&&hypot(f.x-x,f.z-z)<R*.6+7&&y<f.y+16){f.pv-=D;if(f.pv<=0)this.abattre(f,atan2(f.x-x,f.z-z))}for(const e of this.eol||[])if(!e.et&&hypot(e.x-x,e.z-z)<R*.6+5&&y<e.y+20){e.pv-=D;if(e.pv<=0)this.abattre(e,atan2(e.x-x,e.z-z))}}},
  // ---------- Chaque image
  majCasse(dt){
    for(let i=this.vols.length-1;i>=0;i--){const v=this.vols[i],o=v.o;
      if(v.ep){v.t+=dt;const u=min(1,v.t/v.T),y1=sol(v.x1,v.z1)-.05,D=DIM[o.n],ro=mix(v.r0,v.r1,u<1?u*(1.06-.06*u):1),s=abs(sin(ro)),c=cos(ro);o.x=mix(v.x0,v.x1,u);o.z=mix(v.z0,v.z1,u);o.y=mix(v.y0,y1,u)+(v.vy*v.t-.5*v.g*v.t*v.t)*(u<1?1:0)+s*D[0]*.5+(c<0?-c*D[1]:0);o.q.copy(v.b).multiply(QA.setFromAxisAngle(AXZ,ro));if(random()<dt*30)G_FX.p(FUMEE,o.x,o.y+1,o.z,autour0(1),autour0(1),autour0(1),hasard(.6,1.6),.5,2.2,.16,.14,.12,.4,1);
        if(u>=1){o.ro=angle(v.r1);o.vol=0;this.vols.splice(i,1);this.caler(o);G_FORT.sale(o.x,o.z,7);G_FX.poussiere(o.x,y1,o.z,4,14,1.4);G_SON?.a('conteneur_choc'in SONS?'conteneur_choc':'metal_plie',o.x,y1,o.z,1.2,.8);G_ESSAIM.zone(o.x,y1,o.z,3.4,900,{brule:false,geants:false,sansSouffle:1,genre:'chute'});G_SISMIQUE=max(G_SISMIQUE,.3/(1+hypot(o.x-G_J.p.x,o.z-G_J.p.z)*.04))}continue}
      v.vy-=20*dt;o.x+=v.vx*dt;o.y+=v.vy*dt;o.z+=v.vz*dt;o.q.premultiply(QA.setFromAxisAngle(v.ax,v.w*dt));/* Les eclats ont leur origine au milieu du volume, les rochers a leur pied */const g=sol(o.x,o.z)+(o.n[7]==='e'?.15*o.e:-v.r*.5);if(o.y<g&&v.vy<0){o.y=g;v.n++;if(v.n===1&&o.e>.7){G_FX.poussiere(o.x,g,o.z,o.e,4);G_SON?.a('gravats',o.x,g,o.z,.4);G_ESSAIM.zone(o.x,g,o.z,o.e*.9,160,{brule:false,geants:false,sansSouffle:1,pousse:3,genre:'chute'})}if(v.n>3||v.vy>-3.5){o.vol=0;this.vols.splice(i,1);continue}v.vy*=-.32;v.vx*=.55;v.vz*=.55;v.w*=.5}}
    for(let i=this.chutes.length-1;i>=0;i--){const f=this.chutes[i],py=f.n==='pylone',h=py?this.hPyl:f.H||92;f.v+=dt*sin(min(PI/2,f.ch+.03))*(py?.62:.30);f.ch+=f.v*dt;const bx=sin(f.an),bz=cos(f.an),pente=atan2(sol(f.x+bx*h*.8,f.z+bz*h*.8)-f.y,h*.8),fin=PI/2-pente-.03,b=py?f.p0:f.q0;if(f.ch>=fin){f.ch=fin;f.et=2;this.chutes.splice(i,1);const G=G_J.p;for(let k=1;k<=6;k++){const x=f.x+bx*h*k/6,z=f.z+bz*h*k/6,y=sol(x,z);G_FX.poussiere(x,y,z,8,12,1.6);if(dedans(x,z)){G_ESSAIM.zone(x,y,z,6,1500,{brule:false,geants:false,sansSouffle:1,genre:'chute'});G_FORT.zone(x,y+1,z,3.5,400)}G_MAREE.zone(x,y,z,9,1500)}G_SISMIQUE=max(G_SISMIQUE,.8/(1+hypot(f.x-G.x,f.z-G.z)*.006));if(py)G_SON?.a('ecroule',mix(f.x+bx*h*.6,G.x,.3),f.y,mix(f.z+bz*h*.6,G.z,.3),2.4,.8,4)}f.q.setFromAxisAngle(T1.set(bz,0,-bx),f.ch).multiply(b);if(py)this.tendre()}
    // Les colosses renversent ce qu'ils traversent
    this.tc=(this.tc||0)-dt;if(this.tc<0){this.tc=.35;for(const c of G_COLOSSES.L){if(!c.vif)continue;const p=c.p;for(const f of this.fixes)if(f.n==='pylone'&&!f.et&&hypot(f.x-p.x,f.z-p.z)<14)this.abattre(f,c.cap+autour0(.5));for(const e of this.eol||[])if(!e.et&&hypot(e.x-p.x,e.z-p.z)<13)this.abattre(e,c.cap+autour0(.5));for(const o of this.roc)if(!o.parti&&!o.vol&&hypot(o.x-p.x,o.z-p.z)<o.R+3.4)this.heurter(o,9e3,p.x,p.z,5);for(const o of this.obj)if(!o.parti&&!o.vol&&DIM[o.n]&&hypot(o.x-p.x,o.z-p.z)<5.4)this.projeter(o,sin(c.cap),cos(c.cap),hasard(.4,1))}}},
  // ---------- Les cables : chaque portee est recalculee entre ses deux pylones, et repose au sol si l'un d'eux est tombe
  tendre(){const C=this.cab;if(!C)return;const V=C.g.attributes.position.array;for(const s of C.L){const cl=(s.p.et||0)+','+(s.q.et||0)+','+(s.p.ch||0).toFixed(3)+(s.q.ch||0).toFixed(3);if(s.cl===cl)continue;s.cl=cl;const A=T2.copy(s.m).applyQuaternion(s.p.q).add(s.p),B=T3.copy(s.m).applyQuaternion(s.q.q).add(s.q),n=14,bas=s.p.ch||s.q.ch,f=A.distanceTo(B)*(bas?.055:.035);let i=s.i*9;for(let k=0;k<=n;k++){const t=k/n;let x=mix(A.x,B.x,t),y=mix(A.y,B.y,t)-f*4*t*(1-t),z=mix(A.z,B.z,t);if(bas)y=max(y,sol(x,z)+.08);for(const [u,v] of [[0,.05],[.045,-.03],[-.045,-.03]]){V[i++]=x+u;V[i++]=y+v;V[i++]=z+u*.5}}}C.g.attributes.position.needsUpdate=true},
});

// ===== 73-epaves.js
// Les epaves des caravanes d'avant se fouillent : quelques materiaux, et un mot de ceux qui sont passes. Chacune une fois par chapitre, le vent en decouvre d'autres ensuite.
// Quoi : le numero de l'epave dans le decor. mots : ce qu'on y trouve d'ecrit, dans l'ordre des decouvertes
const MOTS=['Un carnet : « Jour 9. On a creusé. On n’aurait pas dû. »','Une photo de famille. Quelqu’un a rayé le désert derrière.','Un ticket du Comptoir : « Retour impossible ».','Un thermos. Le café est encore meilleur que celui de Mado.','Une carte. Le nord est barré trois fois.','Un manuel : « En cas de vibrations, arrêtez la foreuse. » Souligné.','Une radio morte. Elle grésille quand tu t’éloignes.','Un gant. Il n’y a pas l’autre.','Une facture d’eau. Plus chère que le camion.','Un dessin d’enfant : une fourmi, et un très petit bonhomme.','Un journal de bord : « Elles ne chassent pas. Elles écoutent. »','Un porte-clés du Comptoir. La clé n’ouvre rien.','Une liste de noms. Le dernier est écrit à moitié.','Un mot scotché au volant : « Si tu lis ça, prends le reste. »','Une boîte à musique. Elle joue deux notes.','Une boussole. Elle montre la montagne, toujours.'],
BUTIN=[5,9,15,24,36];
class Epaves{
  constructor(){this.L=(G_DECOR?.obj||[]).filter(o=>o.n==='blinde'||o.n==='camion');this.L.forEach((o,i)=>o.fo=i);this.pres=null;this.t=0}
  get etat(){const c=G_P.camp;if(!c.fouille||c.fouille.c<G_P.ch)c.fouille={c:G_P.ch,m:0};return c.fouille}
  pleine(o){return !G_P.atelier&&!o.parti&&!(this.etat.m>>o.fo&1)}
  // Plus c'est loin, plus ca paie. Un blinde cache davantage qu'un camion
  valeur(o){return round(BUTIN[G_P.ch]*(o.n==='blinde'?1.4:1)*lim(.55+hypot(o.p0?.[0]??o.x,o.p0?.[2]??o.z)/130,.8,2))}
  get reste(){return G_P.atelier?0:this.L.filter(o=>this.pleine(o)).length}
  fouiller(o){if(!o||!this.pleine(o))return 0;const v=this.valeur(o),E=this.etat,c=G_P.camp,camp=G_P.phase==='camp',x=o.x,y=sol(o.x,o.z)+1.4,z=o.z;E.m|=1<<o.fo;
    // Paye tout de suite, et garde meme si la mission tourne mal
    c.mat+=v;G_P.mat=camp?c.mat:G_P.mat+v;if(G_PLAN)G_PLAN.pile.length=0;G_P.sauver();G_HUD.materiaux(v,1);const n=(c.lus=((c.lus||0)+1)),m=MOTS[(n-1+3*G_P.d)%MOTS.length];G_HUD.trouve('+'+nb(v)+' matériaux',m);
    G_SON?.j(SONS.caisse_vendue?'caisse_vendue':'ui_vend',.8);G_SON?.a('impact_metal',x,y,z,.7,.8);for(let i=0;i<14;i++)G_FX.p(ETINCELLE,x+autour0(1),y,z+autour0(1),autour0(3),hasard(1,5),autour0(3),.6,.035,.01,3,2,.8,1,1,14,.03);G_FX.poussiere(x,y-1,z,2,8);this.pres=null;return v}
  maj(dt){this.t+=dt;this.pres=null;if(G_P.etat!=='jeu'||G_P.atelier)return;const J=G_J,p=J.p;let b=5.4;for(const o of this.L){if(!this.pleine(o)||o.vol)continue;const d=hypot(o.x-p.x,o.z-p.z);if(d<b&&abs(p.y-sol(o.x,o.z))<4&&!J.pilote){b=d;this.pres=o}
      // Un eclat de verre qui accroche le soleil : on le voit de loin, sans fleche a suivre
      if(d<190){const k=max(0,sin(this.t*1.1+o.fo*2.4))**14*rampe(d,7,22),y=sol(o.x,o.z)+2.3,e=.35+d*.012;if(k>.02)G_FX.p(HALO,o.x+.6,y,o.z+.4,0,0,0,.05,e*1.6,e*1.2,2.6*k,2.1*k,1.2*k,.9)}}}
}
let G_EPAVES=null;

// ===== 73-solides.js
// Ce qui arrete le chasseur, en plus du fort : epaves, os, arbres, mats, bornes, tourelles, robots, vaisseau, machines. Chaque forme vient du modele lui-meme :
// on regarde ou il y a de la matiere entre le genou et la tete, et l'on en fait quelques boites. Rien n'est pose a la main, sauf ce qui tient dans un cylindre.
const BOITES=new Map(),PAS_B=.4;
// n : modele. e : echelle. dy : hauteur du sol sous l'origine du modele. Renvoie [x, z, demi-largeur, demi-longueur, dessus]
function boites(n,e=1,dy=0,bas=.42,haut=2.2){
  const cle=n+'|'+e.toFixed(2)+'|'+dy.toFixed(1);let R=BOITES.get(cle);if(R)return R;R=[];BOITES.set(cle,R);const m=M[n];if(!m)return R;const L=m.lods[min(1,m.lods.length-1)],P=L.a.position,I=L.index,C=new Map(),A=new V3(),B=new V3(),D=new V3(),nT=(I?I.count:P.count)/3;
  for(let t=0;t<nT;t++){const g=k=>I?I.getX(t*3+k):t*3+k,q=(o,i)=>o.set(P.getX(i)*e,P.getY(i)*e-dy,P.getZ(i)*e);q(A,g(0));q(B,g(1));q(D,g(2));if(min(A.y,B.y,D.y)>haut||max(A.y,B.y,D.y)<bas)continue;
    const k=lim(ceil(max(A.distanceTo(B),B.distanceTo(D),D.distanceTo(A))/(PAS_B*.45)),1,60);for(let i=0;i<=k;i++)for(let j=0;j<=k-i;j++){const u=i/k,v=j/k,w=1-u-v,y=A.y*w+B.y*u+D.y*v;if(y<bas||y>haut)continue;const c=floor((A.x*w+B.x*u+D.x*v)/PAS_B)+','+floor((A.z*w+B.z*u+D.z*v)/PAS_B),o=C.get(c);if(o===undefined||y>o)C.set(c,y)}}
  // Des cases aux boites : des bandes, puis des bandes identiques reunies. Le dessus est au plus a hauteur de tete : au-dela, on ne monte pas
  const T_=new Map();for(const [c,y] of C){const [i,j]=c.split(',').map(Number);T_.set(i+j*4096,[i,j,y])}const K=[...T_.values()].sort((a,b)=>a[1]-b[1]||a[0]-b[0]),Q=[];for(const [i,j,y] of K){const d=Q[Q.length-1];if(d&&d.j===j&&d.i1===i-1&&abs(d.y-y)<.55){d.i1=i;d.y=max(d.y,y)}else Q.push({i0:i,i1:i,j,j1:j,y})}
  const F=[];for(const d of Q){const o=F.find(o=>o.j1===d.j-1&&o.i0===d.i0&&o.i1===d.i1&&abs(o.y-d.y)<.55);if(o){o.j1=d.j;o.y=max(o.y,d.y)}else F.push(d)}
  for(const o of F)R.push([(o.i0+o.i1+1)/2*PAS_B,(o.j+o.j1+1)/2*PAS_B,(o.i1-o.i0+1)/2*PAS_B,(o.j1-o.j+1)/2*PAS_B,o.y>haut-.25?9:o.y]);return R}
class Solides{
  constructor(){this.cas=new Map();this.fixes=[];this.eps=0;this.poser()}
  cle(x,z){return floor((x+256)/16)+floor((z+256)/16)*32}
  ranger(o,R){for(let b=floor((o.z-R+256)/16);b<=floor((o.z+R+256)/16);b++)for(let a=floor((o.x-R+256)/16);a<=floor((o.x+R+256)/16);a++){const k=a+b*32,l=this.cas.get(k);l?l.push(o):this.cas.set(k,[o])}}
  // Un modele pose : il tourne autour de la verticale, l'inclinaison compte peu a cette echelle
  modele(n,x,y,z,a,e=1,vu=null,dy=0){const L=boites(n,e,dy);if(!L.length)return null;const R=L.reduce((m,[u,v,p,q])=>max(m,hypot(u,v)+hypot(p,q)),0);return {n,x,y,z,c:cos(a),s:sin(a),L,R,vu}}
  rond(n,x,y,z,r,h,vu=null){return {n,x,y,z,r,h,R:r,vu}}
  cap(q){const d=T7.set(0,0,1).applyQuaternion(q);return atan2(d.x,d.z)}
  // Tout ce qui ne bouge pas, range par cases de seize metres
  poser(){this.cas.clear();const D=G_DECOR,A=o=>{if(o&&abs(o.x)<250&&abs(o.z)<250)this.ranger(o,o.R+1)};if(!D)return;
    for(const o of D.arb)A(this.rond('pin_mort',o.x,o.y,o.z,.30*o.e+.05,o.h*o.e,()=>o.et===0));for(const m of D.mats)A(this.rond('mat',m.x,sol(m.x,m.z),m.z,.13,4.4,()=>!m.et));
    for(const f of D.fixes){if(f.n==='_eolienne'||f.n==='pylone'||abs(f.x)>250||abs(f.z)>250)continue;A(this.modele(f.n,f.x,f.y,f.z,this.cap(f.q),f.e||1,()=>!f.parti,sol(f.x,f.z)-f.y))}
    for(const o of D.roc)if(!o.dur&&o.R>.55)A(this.rond(o.n,o.x,o.y,o.z,o.R*.8,o.R*1.1,()=>!o.parti&&!o.vol));
    {const [x,z]=G_BASE.mat;A(this.rond('hampe',x,sol(x,z),z,.12,5,()=>(G_P?.coeur??1)>SEUIL*.9))}for(const k of CLE){const [x,z]=PORTANTS[k];A(this.rond('portant',x-.05,sol(x,z),z-.35,.5,2.4,()=>G_P&&(G_P.phase==='camp'||G_P.etat==='titre')))}
    A(this.modele('balancier',-9.8,sol(-9.8,-9.6)-.05,-9.6,2.5,1,()=>G_BASE.etat_>=2))}
  // Ce qui bouge, ou change : releve au plus une fois par image, autour du joueur
  mobiles(p){const L=[],pres=(x,z,r)=>abs(x-p.x)<r&&abs(z-p.z)<r;
    for(const o of G_DECOR?.obj||[])if(!o.parti&&!o.vol&&pres(o.x,o.z,9)){const co=abs(sin(o.ro||0))>.5;/* Couchee sur le flanc ou sur le toit : la caisse entiere */if(o.ro)L.push(this.pave(o,co));else L.push(this.modele(o.n,o.x,o.y,o.z,this.cap(o.q),1,null,.05))}
    for(const t of G_TOURS?.L||[])if(pres(t.x,t.z,5)&&!(t.tmp>0&&t.t<.6)){const q=this.modele(t.d.n,t.x,t.y,t.z,t.cap,t.ech||1);if(q)L.push(q)}
    for(const r of G_ROBOTS?.L||[])if(r.a&&r.pv>0&&!(r.ciel>0)&&r!==G_J?.pilote&&pres(r.p.x,r.p.z,6))L.push(this.rond('robot',r.p.x,r.p.y,r.p.z,1.5*mix(.5,1,r.S.h),7*r.S.h));
    for(const b of G_BAUDETS?.L||[])if(b.a&&pres(b.p.x,b.p.z,4))L.push(this.rond('baudet',b.p.x,b.p.y,b.p.z,.42,b.pv>0?1.9:.4));
    const N=G_NAVETTE;if(N?.posee&&pres(N.p.x,N.p.z,48)){const g=sol(N.p.x,N.p.z),o=this.modele(VAIS,N.p.x,g,N.p.z,this.cap(N.q),ECH_N,null,round((g-N.p.y)*2)/2);if(o)L.push(o)}
    for(const c of N?.caisses||[])if(c.h<=0&&pres(c.x,c.z,8))L.push(this.modele('conteneur',c.x,sol(c.x,c.z),c.z,c.a||0,.62));return L.filter(Boolean)}
  pave(o,co){const D=DIM[o.n]||[2.4,2.4];return {n:o.n,x:o.x,y:sol(o.x,o.z),z:o.z,c:cos(this.cap(o.q)),s:sin(this.cap(o.q)),L:[[0,0,(co?D[1]:D[0])/2,3.4,co?D[0]:D[1]]],R:4}}
  // Repousse le cylindre du joueur hors de tout, et rend la hauteur ou poser le pied
  contact(p,r,h,marche,sup){
    if(this.tM!==U.temps.value||!this.mob){this.tM=U.temps.value;this.mob=this.mobiles(p)}const F=this.cas.get(this.cle(p.x,p.z));
    for(let it=0;it<2;it++)for(const G of [F,this.mob])if(G)for(const o of G){const X=p.x-o.x,Z=p.z-o.z,Rm=o.R+r;if(X*X+Z*Z>Rm*Rm||p.y+h<o.y||o.vu&&!o.vu())continue;
      if(o.L){let lx=X*o.c-Z*o.s,lz=X*o.s+Z*o.c;for(const [u,v,a,b,t] of o.L){const top=o.y+t,dx=lx-u,dz=lz-v,qx=lim(dx,-a,a),qz=lim(dz,-b,b),ex=dx-qx,ez=dz-qz,d2=ex*ex+ez*ez;if(d2>=r*r)continue;if(top<=p.y+marche){if(d2<(r*.8)**2)sup=max(sup,top);continue}if(p.y>=top)continue;
          let nx,nz,m;if(d2>1e-8){const d=sqrt(d2);nx=ex/d;nz=ez/d;m=r-d}else{const i=a-abs(dx),j=b-abs(dz);if(i<j){nx=sign(dx||1);nz=0;m=i+r}else{nx=0;nz=sign(dz||1);m=j+r}}lx+=nx*m;lz+=nz*m;p.x=o.x+lx*o.c+lz*o.s;p.z=o.z-lx*o.s+lz*o.c}}
      else{const d=sqrt(X*X+Z*Z),top=o.y+o.h;if(top<=p.y+marche){if(d<o.r+r*.5)sup=max(sup,top);continue}if(p.y>=top)continue;const l=d||.1;p.x=o.x+X/l*Rm;p.z=o.z+Z/l*Rm}}
    return sup}
  // Quelque chose de fixe tient-il deja cette place ? Pour la construction
  pris(x,z,R){for(const o of G_DECOR?.obj||[])if(!o.parti&&hypot(o.x-x,o.z-z)<R+3.4)return 'epave';for(const o of new Set([-1,1].flatMap(a=>[-1,1].flatMap(b=>this.cas.get(this.cle(x+a*R,z+b*R))||[])))){if(o.vu&&!o.vu())continue;if(hypot(o.x-x,o.z-z)<R+(o.r??o.R*.7))return o.n}return ''}
}
let G_SOLIDES=null;

// ===== 74-navette.js
// La navette de ravitaillement : elle arrive par la plaine, freine, reste suspendue au-dessus du camp le temps de descendre un conteneur, puis repart vers la montagne.
// Tout ce qui l'eclaire est continu : deux lumieres a elle, jamais relancees par a-coups, et des flammes attachees aux tuyeres.
// Le vaisseau du Comptoir : tout ce que le camp n'est pas. Sans son modele, l'ancien cargo le remplace
let TUY=[[-20.4,4,-22.9],[20.4,4,-22.9],[-20.4,4,18.1],[20.4,4,18.1]],ECH_N=.36,VAIS='transport';
class Navette{
  constructor(scene,ombres){
    if(M.vaisseau){VAIS='vaisseau';ECH_N=.86;const P=M.vaisseau.points||{},t=[1,2,3,4].map(i=>P['tuyere_'+i]).filter(Boolean);if(t.length===4)TUY=t.map(p=>Array.isArray(p)?p:[p.x,p.y,p.z])}
    this.lot=M[VAIS]?[0,1].map(l=>new LotPiece(scene,ombres,VAIS,l,2)):null;this.lc=M.conteneur?new LotPiece(scene,ombres,'conteneur',0,8):null;this.p=new V3();this.v=new V3();this.q=new T.Quaternion();this.t=-1;this.caisses=[];
    // Le dessous du ventre, large et doux, et la lueur des tuyeres. Elles s'allument et s'eteignent lentement
    this.lum=new T.PointLight(M.vaisseau?0xbfe4ff:0xffb878,0,70,1.6);scene.add(this.lum);
    // Une flamme : un cone ouvert, dessine en additif, qui penche avec la navette
    const g=new T.CylinderGeometry(.5,1,1,20,6,true);g.translate(0,-.5,0);this.fm=new T.ShaderMaterial({transparent:true,depthWrite:false,depthTest:false,side:T.DoubleSide,blending:T.CustomBlending,blendEquation:T.AddEquation,blendSrc:T.OneFactor,blendDst:T.OneMinusSrcAlphaFactor,glslVersion:T.GLSL3,uniforms:{...U,...G_R.zu,f:{value:0}},
      vertexShader:'out float h,z;out vec3 n,w;void main(){h=-position.y;vec4 p=modelMatrix*vec4(position,1.);w=p.xyz;n=normalize(mat3(modelMatrix)*normal);vec4 v=viewMatrix*p;z=-v.z;gl_Position=projectionMatrix*v;}',
      fragmentShader:`in float h,z;in vec3 n,w;uniform sampler2D tP,tBruit;uniform vec4 pj;uniform float temps,f;layout(location=0) out vec4 S;void main(){float d=texelFetch(tP,ivec2(gl_FragCoord.xy),0).r*2.-1.,zs=pj.w/(d+pj.z);if(zs<z)discard;float a=abs(dot(normalize(n),normalize(cameraPosition-w)));float b=texture(tBruit,vec2(w.x*.11+w.z*.07,h*.5-temps*3.1)).r;float k=pow(a,1.7)*pow(1.-h,1.5)*(.55+.9*b)*smoothstep(0.,.04,h)*clamp((zs-z)*.5,0.,1.);float co=pow(a,4.)*pow(1.-h,4.);vec3 c=${M.vaisseau?'vec3(.38,1.05,2.4)*k*1.15+vec3(1.9,2.4,2.8)*co':'vec3(2.7,1.05,.26)*k*1.25+vec3(2.6,2.3,1.9)*co'};S=vec4(c*f,clamp(k*.55+co*.5,0.,.8)*f);}`});
    this.fl=TUY.map(()=>{const m=new T.Mesh(g,this.fm);m.frustumCulled=false;m.renderOrder=7;m.visible=false;G_R.fx.add(m);return m});
  }
  vider(){this.t=-1;this.caisses.length=0;this.eteindre()}
  eteindre(){this.lum.intensity=0;for(const m of this.fl)m.visible=false;this.f=0}
  // mode : 'livre' elle depose un conteneur ; 'part' elle est deja la, et s'en va (premiere mission)
  venir(mode='livre',x=-26,z=30){if(this.t>=0)return;this.mode=mode;this.part=0;this.t=mode==='part'?9.2:0;this.x=x;this.z=z;this.f=mode==='part'?1:0;this.son=0;this.c=mode==='livre'?{x,z,y:0,h:0,etat:0}:null;this.placer()}
  get la(){return this.t>=0}
  get posee(){return this.t>=0&&this.mode==='pose'&&!this.part&&this.t>=12.3}
  // Le camp a ete refait pendant qu'il attendait : il n'a pas bouge
  reposer(){this.mode='pose';this.part=0;this.x=QUAI[0];this.z=QUAI[1];this.t=12.4;this.f=.16;this.c=null;this.placer()}
  partir(){if(this.t>=0&&this.mode==='pose'&&!this.part){this.part=1;this.son=0;if(this.t<12.4)this.t=max(this.t,12.4)}}
  // Trajectoire douce, sans cassure de vitesse : arrivee du sud-ouest, station, depart au nord-est
  chemin(t,o){const {x,z}=this,A=T6.set(x-430,Y0+150,z+620),H=26,po=this.mode==='pose',dep=max(0,t-(po?12.4:10.6)),u=doux(min(1,t/7.2)),e=1-(1-u)*(1-u);o.set(mix(A.x,x,e),mix(A.y,Y0+H,doux(min(1,t/7.6))),mix(A.z,z,e));if(po)o.y=mix(o.y,sol(x,z)+3.1,doux(lim((t-7.2)/5,0,1)))+sin(U.temps.value*.9)*.10;else o.y+=sin(t*1.1)*.35;if(dep>0){const k=dep*dep*(1+dep*.10);o.x+=k*3.1;o.y+=k*2.0;o.z-=k*6.4}return o}
  placer(){const p=this.chemin(this.t,this.p),a=this.chemin(this.t+.12,T1),b=this.chemin(max(0,this.t-.12),T2);this.v.copy(a).sub(b).divideScalar(.24);const ac=T3.copy(a).add(b).addScaledVector(p,-2).divideScalar(.0144),vh=hypot(this.v.x,this.v.z),cv=vh>3?atan2(this.v.x,this.v.z):this.cap??0;if(this.cap===undefined||this.t<.02)this.cap=cv;this.cap=angle(this.cap+lim(angle(cv-this.cap),-.012,.012)*(vh>3?1:0));const c=cos(this.cap),s=sin(this.cap),av=ac.x*s+ac.z*c,la=ac.x*c-ac.z*s;this.ta=(this.ta||0)+(lim(av*.018,-.30,.34)-(this.ta||0))*.06;this.ro=(this.ro||0)+(lim(-la*.02,-.35,.35)-(this.ro||0))*.06;this.q.setFromEuler(EUL.set(this.ta,this.cap,this.ro,'YXZ'))}
  maj(dt){
    for(const c of this.caisses)if(c.vy!==undefined&&c.h>0){c.vy+=16*dt;c.h=max(0,c.h-c.vy*dt);if(!c.h){const y=sol(c.x,c.z);G_FX.poussiere(c.x,y,c.z,6,22,1.6);G_SON?.a('largage',c.x,y+1,c.z,1);G_FX.sec=max(G_FX.sec,.5/(1+hypot(c.x-G_J.p.x,c.z-G_J.p.z)*.05))}}
    if(this.t<0)return;this.t+=dt;if(this.mode==='pose'&&!this.part&&this.t>12.4)this.t=12.4;if(this.t>(this.mode==='pose'?23:21)){this.t=-1;this.eteindre();return}this.placer();const p=this.p,sl=sol(p.x,p.z),h=p.y-sl,pres=1-rampe(h,26,95);this.f+=((this.posee?.16:this.t>17?.9:1)-this.f)*vers(1.2,dt);
    if(!this.son&&this.t>1.2){this.son=1;G_SON?.a('decollage',p.x,p.y,p.z,1.6,1.12,4)}G_SON?.boucle(SONS.vaisseau?'vaisseau':SONS.navette?'navette':'reacteur_loin',this.f*.9/(1+p.distanceTo(G_J.p)*.018));
    // Lumiere : elle suit la navette, faiblit avec la hauteur, et ne traverse jamais le sol
    this.lum.position.set(p.x,p.y-7.5,p.z);this.lum.intensity=this.f*(VAIS==='vaisseau'?mix(260,120,U.nuit.value):mix(420,560,U.nuit.value))*(.35+.65*pres);
    TUY.forEach(([x,y,z],i)=>{const m=this.fl[i],o=T4.set(x,y,z).multiplyScalar(ECH_N).applyQuaternion(this.q).add(p),L=(5.2+1.2*sin(U.temps.value*31+i*2))*this.f;m.visible=true;m.position.copy(o);m.quaternion.copy(this.q);m.scale.set(1.0,L,1.0);m.updateMatrixWorld();if(random()<dt*22*this.f)G_FX.p(HALO,o.x,o.y-.4,o.z,this.v.x,this.v.y,this.v.z,.09,2.6,2.1,1.0,.62,.34,.55*this.f)});this.fm.uniforms.f.value=this.f;
    // Le souffle chasse le sable
    if(h<52&&dedans(p.x,p.z)){let n=dt*70*pres*this.f;while(random()<n){n--;const a=random()*TAU,r=hasard(2,12),X=p.x+cos(a)*r,Z=p.z+sin(a)*r;G_FX.p(FUMEE,X,sol(X,Z)+.2,Z,cos(a)*hasard(8,17),hasard(.3,1.6),sin(a)*hasard(8,17),hasard(1,2.3),.5,hasard(2.4,4.6),.52,.40,.27,.30,1.1,0,0,1)}}
    const c=this.c;if(c&&this.t>7.0){if(c.etat===0){c.etat=1;c.x=p.x;c.z=p.z}if(c.etat===1){const u=doux((this.t-7.0)/2.6);c.x=p.x;c.z=p.z;c.h=mix(h-2.6,2.6,u);if(this.t>9.7){c.etat=2;c.vy=1;this.caisses.push(c);if(this.caisses.length>6)this.caisses.shift();this.c=null;G_P?.ravitaille?.()}}}
  }
  dessiner(cam){const c=cam.position;if(this.lot){for(const l of this.lot)l.debut();if(this.t>=0){const p=this.p,q=this.q;this.lot[p.distanceTo(c)<160?0:1].ajoute(p.x,p.y,p.z,ECH_N,q.x,q.y,q.z,q.w,16777215,0,.3,-1,0,0,0,2.2)}for(const l of this.lot)l.fin()}
    if(this.lc){this.lc.debut();const f=o=>{QA.setFromAxisAngle(HAUT,(o.a??=hasard(-.6,.6))+(o.etat===1?sin(this.t*1.7)*.05:0));this.lc.ajoute(o.x,sol(o.x,o.z)+o.h,o.z,.62,QA.x,QA.y,QA.z,QA.w)};for(const o of this.caisses)f(o);if(this.c&&this.c.etat===1){f(this.c);const o=this.c,y=sol(o.x,o.z)+o.h+1.6;for(const [a,b] of [[-1.4,-.5],[1.4,-.5],[-1.4,.5],[1.4,.5]])G_FX.trait(T4.set(this.p.x,this.p.y-3,this.p.z),T5.set(o.x+a,y,o.z+b),.022,.05,.016,.016,.018)}this.lc.fin()}}
}
let G_NAVETTE=null;
// Ou le vaisseau se pose : au bord du camp, face aux comptoirs
const QUAI=[-41,29];

// ===== 75-tourelles.js
// Tourelles et mines, posees ou le joueur veut. Elles tiennent un angle, chauffent, s'abiment, et l'Essaim vient les croquer.
// des : gardes gagnees avant de pouvoir le construire. bat : assemble en pieces du fort, donc destructible morceau par morceau.
// feu : compte dans les places de tourelles. allie : compte dans les places d'allies
const DEFENSES={
  butte:{nom:'Butte',txt:'Quatre mètres de terre tassée, un sommet plat de huit mètres, une rampe derrière pour monter. Les tourelles tirent par-dessus la foule.',prix:22,des:1,max:10,terre:1},
  fosse:{nom:'Fossé',txt:'Treize mètres de sol meuble. Elles y perdent les quatre cinquièmes de leur vitesse et s’y entassent. Une grenade dedans.',prix:16,des:1,max:16,terre:1},
  tour_guet:{nom:'Tour de guet',txt:'Six mètres. Elles passent dessous sans pouvoir grimper, mais elles en rongent les pieds. Bondis au pied pour monter.',prix:38,des:1,max:6,bat:1},
  tour_haute:{nom:'Grande tour',txt:'Onze mètres. On voit la plaine entière, et on recharge deux fois plus vite.',prix:120,des:5,max:3,bat:1},
  sacs:{nom:'Sacs de sable',txt:'Un parapet à hauteur de genou. Elles ralentissent, tu tires par-dessus.',prix:6,des:1,max:40,bat:1,vieux:1},
  barricade:{nom:'Barricade',txt:'Trois mètres de tôle soudée. Elle s’accroche au bout de la voisine. Ça gagne du temps, pas plus.',prix:11,des:1,max:60,bat:1,vieux:1},
  mitrailleuse:{nom:'Mitrailleuse',txt:'Deux canons lourds, soixante-six mètres. Elle couvre un côté pendant que tu tiens l’autre.',prix:64,des:2,pv:900,port:66,cad:12,deg:7,n:'tour_mitrailleuse',feu:1},
  plancher:{nom:'Plancher',txt:'Six mètres sur six, à deux mètres quarante. S’empile jusqu’à quatre étages. De haut, tu recharges deux fois plus vite.',prix:32,des:3,max:32,bat:1,vieux:1},
  eclaireur:{nom:'Éclaireur',txt:'Un allié léger et rapide. Il tient son poste et couvre ton dos.',prix:96,des:4,allie:1},
  mur:{nom:'Mur',txt:'Six mètres de béton, accrochés bout à bout. Elles l’escaladent, ou montent sur leurs mortes.',prix:28,des:5,max:48,bat:1,vieux:1},
  mine:{nom:'Quatre mines',txt:'Un pas de trop, un cratère.',prix:36,des:5,pv:1,n:'mine',max:48,lot:4},
  flammes:{nom:'Lance-flammes',txt:'Dix-neuf mètres de feu sur ce qui arrive au contact.',prix:130,des:6,pv:1100,port:19,cad:12,deg:9.5,n:'tour_flammes',feu:1},
  robot:{nom:'Marcheur',txt:'Vingt tonnes, un canon rotatif et des missiles. Lui aussi fait peur.',prix:310,des:7,allie:1},
  mortier:{nom:'Mortier',txt:'Pilonne de vingt-deux à cent trente-cinq mètres. Fait pour le défilé.',prix:190,des:8,pv:700,port:135,cad:.48,deg:105,n:'tour_mortier',feu:1},
  bobine:{nom:'Bobine',txt:'Paralyse jusqu’à neuf insectes à vingt-deux mètres.',prix:170,des:9,pv:800,port:22,cad:1.2,deg:26,n:'tour_bobine',feu:1},
},TAILLES={butte:[16.6,3.7,21],fosse:[14,.4,10.6],tour_guet:[4.4,6,4.4],tour_haute:[5.4,11,5.4],mur:[6,3.6,.7],barricade:[3,2.3,.7],sacs:[2.4,1.1,.8],plancher:[6,2.4,6],robot:[4,7,4],eclaireur:[2,3.4,2],mine:[4,.4,4]};
class Tourelles{
  constructor(scene,ombres){
    this.lots={};for(const d of Object.values(DEFENSES)){const m=d.n&&M[d.n];if(!m)continue;this.lots[d.n]=m.os&&d.n!=='mine'?[0,1,2,3].filter(l=>l<m.lods.length).map(l=>new LotActeur(scene,ombres,d.n,l,14,'tour')):[0,1].map(l=>new LotPiece(scene,ombres,d.n,l,40))}
    this.L=[];this.mines=[];this.poses=Array.from({length:26},()=>null);
  }
  vider(){this.L.length=0;this.mines.length=0;this.cacher()}
  cacher(){this.spectre?.cacher()}
  compte(k){return DEFENSES[k].terre?G_BASE.terres.filter(o=>o.k===k).length:k==='mine'?new Set(this.mines.map(m=>m.ref||m)).size*4:DEFENSES[k].bat?G_FORT.O.filter(o=>o.k===k&&(o.E.length<o.n||o.E.filter(e=>e.vif>e.n*.34).length>o.n*.34)).length:DEFENSES[k].allie?G_ROBOTS.compte(k):this.L.filter(t=>t.k===k&&t.pv>0).length}
  get feux(){let n=0;for(const t of this.L)if(t.pv>0&&!t.tmp)n++;return n}
  liste(){return Object.keys(DEFENSES).filter(k=>!DEFENSES[k].vieux&&G_P.offre(k).etat!=='ferme')}
  // Pourquoi un ouvrage ne va pas la, en clair. Vide : il y va
  raison(p,k,libre){const D=DEFENSES[k];if(!D)return 'Pas ici';const r=hypot(p.x,p.z);if(!G_BASE.permis(p.x,p.z,libre))return r<12?'Trop près de la foreuse':'Trop loin du camp : '+round(G_BASE.C.rayon)+' mètres au plus';
    if(D.terre){const bu=k==='butte',R=bu?9:5.5;if(r<(bu?17:12))return 'Trop près de la foreuse';if(G_BASE.terres.some(o=>hypot(o.x-p.x,o.s-p.z)<(bu===(o.k==='butte')?bu?8:7:14)))return 'Trop près d’un autre terrassement';if(G_FORT.autour(p.x,p.z,R).some(e=>hypot(e.x-p.x,e.z-p.z)<R+e.R*.6)||COMPTOIRS.some(c=>hypot(c.x-p.x,c.z-p.z)<R+3)||this.L.some(t=>t.pv>0&&hypot(t.x-p.x,t.z-p.z)<R))return 'Il y a déjà quelque chose là';if(G_SOLIDES?.pris(p.x,p.z,R)==='epave')return 'Une épave occupe la place';if(normaleDe(H0,p.x,p.z,T1,4).y<.90)return 'Le sol est trop en pente';return ''}
    if(G_SOLIDES?.pris(p.x,p.z,D.allie?1.6:k==='mine'?2.4:max(...TAILLES[k]?.filter((v,i)=>i!==1)||[2.4])*.42)==='epave')return 'Une épave occupe la place';if(!D.bat&&!D.allie&&praticable(p.x,p.z)>sol(p.x,p.z)+.6&&![...G_P.camp.base,...G_BASE.neufs].some(o=>o.k==='plancher'&&!o.m&&hypot(o.x-p.x,o.s-p.z)<4.3))return 'Il y a déjà quelque chose là';
    if(this.va(p,k,libre))return '';if(normaleDe(HS,p.x,p.z,T1,2).y<(D.bat?.94:.9)&&!(p.h>0))return 'Le sol est trop en pente';return 'Il y a déjà quelque chose là'}
  valide(p,k,libre){return !this.raison(p,k,libre)}
  // La place la plus proche qui convienne, a R metres au plus : assez pour aider, trop peu pour que l'apercu quitte la souris
  proche(p,k,R=2.5){if(p.h>0||!this.raison(p,k))return p;const x=p.x,z=p.z,J=G_J.p,C=this.pr_??={};/* La recherche coute : elle ne se refait que si l'on a bouge */if(C.k===k&&abs(C.x-x)+abs(C.z-z)<.35&&C.n===G_P.camp.base.length+G_BASE.neufs.length&&U.temps.value-C.t<1.5){if(C.ok&&!this.raison({x:C.X,z:C.Z,h:0,a:p.a},k)){p.x=C.X;p.z=C.Z;p.y=sol(p.x,p.z);p.glisse=1}return p}Object.assign(C,{k,x,z,n:G_P.camp.base.length+G_BASE.neufs.length,t:U.temps.value,ok:0});for(let r=.5;r<=R;r+=.5)for(let q=0,n=ceil(6+r*1.6);q<n;q++){const a=q/n*TAU+(G_J.lacet||0);p.x=x+sin(a)*r;p.z=z+cos(a)*r;if(!this.raison(p,k)){const y=praticable(p.x,p.z);p.y=abs(y-J.y)<2.6?y:sol(p.x,p.z);p.glisse=1;C.ok=1;C.X=p.x;C.Z=p.z;return p}}p.x=x;p.z=z;return p}
  // p.a : angle, p.h : hauteur de pose d'un plancher
  va(p,k,libre){const D=DEFENSES[k];if(!G_BASE.permis(p.x,p.z,libre))return false;if(D.bat&&PONTS[k]?.[0]>3&&G_FORT.autour(p.x,p.z,4).some(e=>G_FORT.ecart(e,p.x,p.z)<PONTS[k][1]+.6))return false;if(D.bat&&LONG[k]){const l=LONG[k]*.45,c=cos(p.a||0),s=sin(p.a||0);if(!G_BASE.permis(p.x+c*l,p.z-s*l,libre)||!G_BASE.permis(p.x-c*l,p.z+s*l,libre))return false}const pe=normaleDe(HS,p.x,p.z,T1,D.bat||D.allie?2:1).y;if(D.allie)return pe>.9&&!G_FORT.autour(p.x,p.z,1).some(e=>e.y<Y0+3&&(e.R>4?G_FORT.ecart(e,p.x,p.z)<.6+1.6*ALLIES[k].h:hypot(e.x-p.x,e.z-p.z)<e.R*.8+2.4*ALLIES[k].h))&&!G_ROBOTS.L.some(r=>r.a&&r.pv>0&&hypot(r.x0-p.x,r.z0-p.z)<2.6*(ALLIES[k].h+r.S.h));return (pe>(D.bat?.94:.80)||p.h>0)&&!this.L.some(t=>t.pv>0&&hypot(t.x-p.x,t.z-p.z)<(D.bat?k==='plancher'?(p.h>0?0:3.6):1.7:2.2))&&!(k==='mine'&&this.mines.some(m=>hypot(m.x-p.x,m.z-p.z)<1.5))&&(!D.bat||G_FORT.libre(k,p.x,p.z,p.a||0,p.h||0)&&(G_P.etat==='titre'||hypot(p.x-G_J.p.x,p.z-G_J.p.z)>(k==='plancher'&&!(p.h>G_J.p.y-sol(p.x,p.z)-.5)?4.3:.9)))}
  // Achat en pleine bataille : l'ouvrage rejoint la base si l'on gagne
  construire(k,p,cap){const o=G_P.offre(k),D=DEFENSES[k];if(o.etat!=='libre'||G_P.phase!=='vague'&&G_P.phase!=='camp'||!this.valide(p,k)){G_SON?.j('ui_refus');return false}G_P.mat-=o.prix;if(p.a!==undefined)cap=p.a;const q={k,x:+p.x.toFixed(2),s:+p.z.toFixed(2),a:+cap.toFixed(3)};if(D.bat&&p.h>.1)q.h=+p.h.toFixed(2);if(D.terre){G_BASE.terrasserUn(q);for(let i=0;i<10;i++)G_FX.poussiere(p.x+autour0(6),p.y+.5,p.z+autour0(6),3,8,1.2);G_SON?.a(SONS.pose_terre?'pose_terre':SONS.eboulement?'eboulement':'creuse',p.x,p.y,p.z,1.3)}else if(D.allie){const r=G_ROBOTS.poster(k,p.x,p.z,cap,1);if(r)r.ref=q;G_HUD?.dire('Allié en poste',1.6)}else if(D.bat)G_FORT.batir(k,p.x,p.z,cap,G_P.phase==='camp',q.h||0).ref=q;else if(k==='mine')for(const [a,b] of QUATRE)this.poser(k,{x:p.x+a,z:p.z+b,y:praticable(p.x+a,p.z+b)},cap,q);else{const h=p.y-sol(p.x,p.z);if(h>.4)q.h=+h.toFixed(2);this.poser(k,p,cap,q)}if(G_P.phase==='camp'){const C=G_P.camp;if(G_PLAN)G_PLAN.pile.length=0;C.base.push(q);if(!G_P.atelier)C.mat=round(G_P.mat);G_P.sauver()}else G_BASE.neufs.push(q);G_SON?.j('ui_achat',.6);return true}
  poser(k,p,cap,ref=null){
    const d=DEFENSES[k];if(k==='mine'){this.mines.push({ref,x:p.x,y:p.y,z:p.z,t:0,g:random()*6});if(enBataille())G_SON?.a('tour_pose',p.x,p.y,p.z,.5,1.5);return}
    // Une pose par tourelle, epaves comprises. Une pose remplacee rend sa ligne d'animation : il n'y en a que cent soixante pour tout le jeu
    const prise=n=>this.L.some(t=>t.ip===n);let i=this.poses.findIndex((q,n)=>!prise(n)&&(!q||q.nomM===d.n));if(i<0)i=this.poses.findIndex((q,n)=>!prise(n));if(i<0){const e=this.L.findIndex(t=>t.pv<=0);if(e<0)return;i=this.L[e].ip;this.L.splice(e,1)}const an=this.poses[i];let P=an;if(!an||an.nomM!==d.n){P=new Pose(d.n);if(an){P.ligne=an.ligne;ligneLibre--}}P.nomM=d.n;this.poses[i]=P;
    const m=M[d.n],h=m.os.p[m.os.i.tete]?.y??1.4;this.L.push({ref,k,d,P,ip:i,x:p.x,y:p.y,z:p.z,cap,pv:d.pv,pan:0,til:k==='mortier'?.95:0,c:0,ang:0,chaud:0,re:0,v:-1,g:0,t:0,h,pop:0,ecl:0,n:0});const t=this.L[this.L.length-1];if(enBataille()){G_SON?.a('tour_pose',p.x,p.y,p.z,1.1);G_FX.poussiere(p.x,p.y,p.z,2,8)}else t.pop=1;return t;
  }
  maj(dt,J,actif){
    if(actif&&!J.bot&&appuyeA('KeyT'))G_P.demanderPlan();
    // Plus rien dessous : elles tombent, et se brisent de haut
    for(const t of this.L){const g=praticable(t.x,t.z);if(t.y>g+.45&&!enBataille()){t.y=g;t.vy=0}if(t.y>g+.45||t.vy){t.vy=(t.vy||0)+20*dt;t.y=max(g,t.y-t.vy*dt);if(t.y<=g+.01){const v=t.vy;t.vy=0;if(v>6){G_FX.poussiere(t.x,g,t.z,2.5,9);if(t.pv>0)this.blesser(this.L.indexOf(t),v>9?1e6:t.d.pv*.4,t.x,t.z)}}}}for(const m of this.mines){const g=praticable(m.x,m.z);if(m.y>g+.2||m.vy){m.vy=(m.vy||0)+20*dt;m.y=max(g,m.y-m.vy*dt);if(m.y<=g+.01)m.vy=0}}
    // Celles qu'un Convoyeur pose ne durent qu'un temps
    for(let i=this.L.length-1;i>=0;i--){const t=this.L[i];if(t.tmp&&((t.tmp-=dt)<=0||t.pv<=0)){this.L.splice(i,1);G_FX.poussiere(t.x,t.y,t.z,2,7);G_FX.p(ECLAT,t.x,t.y+.8,t.z,0,0,0,.08,.4,1.4,1.2,1.0,.6,.6)}}
    for(const t of this.L){t.t+=dt;t.pop=min(1,t.pop+dt*2.6);t.ecl=max(0,t.ecl-dt*22);t.chaud=max(0,t.chaud-dt*.25);if(t.pv<=0){if(random()<dt*3)G_FX.p(FUMEE,t.x+autour0(.4),t.y+1.2,t.z+autour0(.4),autour0(.3),hasard(1,2),autour0(.3),hasard(2,4),.3,1.7,.08,.075,.07,.45,.5,-.4);if(random()<dt*1.4)G_FX.p(ETINCELLE,t.x,t.y+1.3,t.z,autour0(4),hasard(2,6),autour0(4),.5,.04,.01,3,2,.8,1,1,14,.03);continue}
      if(t.pop<1)continue;const d=t.d,x=t.x,y=t.y+t.h*(t.ech||1),z=t.z,fd=t.mul||G_P.fd,pa=t.tmp?'poste':'tour';t.re-=dt;
      if(t.re<=0){const av=t.v;t.re=hasard(.16,.3);t.v=-1;if(!enBataille())continue;if(t.k!=='bobine'){const mn=t.k==='mortier'?22:0,R=d.port,B=[];for(const r of [min(R,24),R]){B.length=0;G_ESSAIM.autour(x,z,r,(i,q)=>{const l=sqrt(q);if(l<mn||fPor[i])return;const s=t.k==='mortier'?-pNb[lim(floor((fX[i]+256)*.5),0,PN-1)+PN*lim(floor((fZ[i]+256)*.5),0,PN-1)]*12+l*.2+random()*8:l*(fEsp[i]===1?.8:1)+(fX[i]===0?0:abs(angle(atan2(fX[i]-x,fZ[i]-z)-t.cap-t.pan))*5)-(i===av?9:0);/* Elle finit ce qu'elle a commence */if(B.length<9||s<B[B.length-1][0]){B.push([s,i,l]);B.sort((u,v)=>u[0]-v[0]);if(B.length>9)B.pop()}});for(const [,i,l] of B)if(t.k==='mortier'||this.voit(t,x,y,z,i,l)){t.v=i;t.gen=fGen[i];break}if(t.v>=0)break}for(let q=0;q<GEANTS.length;q++){const g=GEANTS[q];if(g.vif&&g.centre(T1)&&hypot(T1.x-x,T1.z-z)<R&&t.v<0)t.v=-10-q}}}
      if(t.k==='bobine'){t.c-=dt;if(t.c<=0&&enBataille()){let n=0,k=0;const o=T2.set(x,t.y+(M[d.n].points?.haut?.y??3)-.2,z).clone();const L=[];G_ESSAIM.autour(x,z,d.port,(i,q)=>{if(L.length<30)L.push(i)});for(const i of L){if(n>=9)break;const c=G_ESSAIM.centre(i,T3);G_FX.arc(o,c.clone(),[.5,1.2,2.8],.05,.16);k+=G_ESSAIM.blesser(i,d.deg*G_P.fd*G_P.puissance,{genre:'arc',sonne:1.5,par:'tour'});n++}if(n){t.c=1/d.cad;t.ecl=1;G_FX.lumiere(o.x,o.y,o.z,170,.45,.75,1,26,9);G_SON?.a('arc',o.x,o.y,o.z,1);G_ARMES.compter(k);t.n+=k}else t.c=.15}continue}
      if(!G_ESSAIM.vivante(t.v,t.v>=0?t.gen:undefined)){t.v=-1;t.pan+=sin(t.t*.7)*dt*.3;continue}
      const c=G_ESSAIM.centre(t.v,T3),dx=c.x-x,dy=c.y-y,dz=c.z-z,l=hypot(dx,dz),pv=angle(atan2(dx,dz)-t.cap),mo=t.k==='mortier',tv=mo?.95:atan2(dy,l);t.pan=angle(t.pan+lim(angle(pv-t.pan),-4.2*dt,4.2*dt));t.til+=lim(tv-t.til,-3*dt,3*dt);t.c-=dt;const e=abs(angle(pv-t.pan));if(e>.09||t.c>0)continue;t.c=max(t.c,-dt)+1/d.cad;
      if(t.tmp)G_ARMES.auteur=t.id;this.tenir(t);const P=M[d.n].points,al=t.alt=!t.alt,b=this.point(t,al&&P.bouche2?'bouche2':'bouche',T4),D=T5.copy(c).sub(b).normalize();t.ecl=1;t.chaud=min(1,t.chaud+.02);t.rec=1;
      if(t.k==='mitrailleuse'){D.x+=autour0(.018);D.y+=autour0(.014);D.z+=autour0(.018);D.normalize();const k=G_ARMES.balle(b.clone(),D.clone(),{deg:d.deg*fd,port:d.port+20,perce:2,pousse:5,par:pa},'balle',b.clone(),[2.6,1.4,.4],random()<.6)[0];G_ARMES.compter(k);t.n+=k;G_FX.p(ECLAT,b.x,b.y,b.z,0,0,0,.045,.25,.6,2.8,1.35,.38,.9);G_FX.p(FEU,b.x,b.y,b.z,D.x*12,D.y*12,D.z*12,.07,.08,.24,2.8,1.35,.38,.9,2);if(random()<.4)G_FX.lumiere(b.x,b.y,b.z,40,1,.7,.35,14,26);if(random()<.55)G_SON?.a('tour_tir',b.x,b.y,b.z,.8);if(random()<.5)G_ARMES.douilles.ajoute(x,y,z,cos(t.t*9)*3,2,sin(t.t*9)*3,1.3)}
      else if(t.k==='flammes'){let k=0;for(let i=0;i<3;i++){const v=hasard(18,28);G_FX.p(FEU,b.x,b.y,b.z,D.x*v+autour0(2),D.y*v+autour0(1.4),D.z*v+autour0(2),hasard(.45,.8),.12,hasard(1.4,2.5),2.7,1.02,.2,.95,.8,-2,0,1)}G_ESSAIM.autour(x+D.x*8,z+D.z*8,11,i=>{const q=T1.set(fX[i]-x,0,fZ[i]-z),r=q.length();if(r<d.port&&abs(angle(atan2(q.x,q.z)-t.cap-t.pan))<.34)k+=G_ESSAIM.blesser(i,d.deg*fd*G_P.puissance*(random()<.5?2:0),{genre:'feu',feu:4,feuD:11,par:pa})});G_ARMES.compter(k);t.n+=k;if(random()<.1)G_ARMES.enflammer(x+D.x*hasard(5,14),z+D.z*hasard(5,14),1.7,3,1,pa);if(random()<.25)G_FX.lumiere(x+D.x*5,y,z+D.z*5,90,1,.52,.18,24,9);G_SON?.a('flamme_allume',x,y,z,.18)}
      else if(mo){const tx=c.x+(t.v>=0?fVX[t.v]:0)*2,tz=c.z+(t.v>=0?fVZ[t.v]:0)*2,di=hypot(tx-b.x,tz-b.z),T0=max(1.5,sqrt(di*2/15)*.92),vy=(praticable(tx,tz)-b.y)/T0+.5*15*T0;G_ARMES.pr.push({ty:'obus',p:b.clone(),v:new V3((tx-b.x)/T0,vy,(tz-b.z)/T0),t:0,R:6.2,D:d.deg*G_P.fd});G_SON?.a('roquette',b.x,b.y,b.z,.57,.7);G_FX.p(ECLAT,b.x,b.y,b.z,0,0,0,.07,.5,1.4,2.8,1.35,.38,1);for(let i=0;i<8;i++)G_FX.p(FUMEE,b.x,b.y,b.z,autour0(2),hasard(2,7),autour0(2),hasard(1,2),.3,1.8,.5,.48,.45,.5,1.6);G_FX.lumiere(b.x,b.y,b.z,150,1,.7,.35,22,16)}
      if(t.tmp)G_ARMES.auteur=null;
    }
    // L'Essaim croque les tourelles : une petite carte des proies lui sert a les reperer
    this.tc=(this.tc||0)-dt;if(this.tc<0){this.tc=.35;PROIES.fill(0);const ep=this.L.filter(t=>t.pv<=0);if(ep.length>6){G_FX.poussiere(ep[0].x,ep[0].y,ep[0].z,2,6);this.L.splice(this.L.indexOf(ep[0]),1)}this.L.forEach((t,i)=>{if(t.pv>0)PROIES[cel4(t.x,t.z)]=i+1});G_ROBOTS?.L.forEach((q,i)=>{if(q.a&&q.pv>0&&!(q.ciel>0))PROIES[cel4(q.x,q.z)]=200+i});G_BAUDETS?.L.forEach((q,i)=>{if(q.a&&q.pv>0)PROIES[cel4(q.x,q.z)]=220+i})}
    for(let k=this.mines.length-1;k>=0;k--){const m=this.mines[k];m.t+=dt;if(m.t<1)continue;let n=0;G_ESSAIM.autour(m.x,m.z,2.3,i=>n++);if(n>=2||n&&random()<dt*4){this.mines.splice(k,1);G_ARMES.explosion(m.x,m.y+.3,m.z,6.4,230,{tour:1})}}
  }
  voit(t,x,y,z,i,l){const c=G_ESSAIM.centre(i,T1),d=T2.set(c.x-x,c.y-y,c.z-z),L=d.length();d.divideScalar(L);const o=T6.set(x+d.x*1.6,y+d.y*1.6,z+d.z*1.6);return L<3||G_FORT.rayon(o,d,L-1.6)>=L-1.7&&rayonSol(o,d,L-1.6)>=L-2.2}
  blesser(k,d,x,z){const t=this.L[k];if(!t||t.pv<=0)return;t.pv-=d;for(let i=0;i<3;i++)G_FX.p(ETINCELLE,t.x+autour0(.5),t.y+hasard(.5,1.6),t.z+autour0(.5),autour0(6),hasard(1,7),autour0(6),.4,.04,.01,3,2,.8,1,1,14,.03);if(random()<.4)G_SON?.a('impact_metal',t.x,t.y+1,t.z,.8);if(t.pv<=0){G_SON?.a('tour_meurt',t.x,t.y,t.z,1.3);G_ARMES.explosion(t.x,t.y+.8,t.z,4.2,90,{sansFort:1,tour:1});G_HUD?.dire(t.d.nom+' : détruite',1.6)}}
  // Position d'un point du modele dans le monde
  // La pose suit la visee. Refaite avant chaque tir aussi : la balle part du canon, que la tourelle soit dessinee ou non
  tenir(t){const o=t.P.o.i,P=t.P.repos(),mort=t.pv<=0;if(o.pivot!==undefined)P.tourne('pivot',0,t.pan);if(o.tete!==undefined)P.tourne('tete',mort?.45:-t.til+.05*(1-t.pop),0,mort?.2:0);if(o.canons!==undefined&&t.k!=='bobine')P.d[o.canons].set(0,0,-.10*(t.rec||0));return P.calcul()}
  point(t,n,o){const m=M[t.d.n],P=t.P,os=n.startsWith('bouche')&&m.os.i.canons!==undefined?'canons':m.os.i.tete!==undefined?'tete':m.os.noms[0];P.point(os,m.points[n],o);o.multiplyScalar(t.ech||1);const c=cos(t.cap),s=sin(t.cap),x=o.x*c+o.z*s,z=-o.x*s+o.z*c;return o.set(x+t.x,o.y+t.y,z+t.z)}
  dessiner(cam,fr){
    for(const k in this.lots)for(const l of this.lots[k])l.debut();const c=cam.position,b=G_ESSAIM.bo;
    for(const vif of [true,false])for(const t of this.L){const L=this.lots[t.d.n];if(!L||t.pv>0!==vif)continue;const d=hypot(t.x-c.x,t.y-c.y,t.z-c.z),P=t.P;t.rec=max(0,(t.rec||0)-dtG*9);this.tenir(t).ecrire();b.center.set(t.x,t.y+1,t.z);b.radius=3;if(d>30&&!fr.intersectsSphere(b))continue;const l=L[min(L.length-1,d<16?0:d<45?1:d<110?2:3)];l.ajoute(t.x,t.y-(1-doux(t.pop))*.6,t.z,(doux(t.pop)*.25+.75)*(t.ech||1),QA.setFromAxisAngle(HAUT,t.cap),P.ligne,max(0,t.pv/t.d.pv),t.chaud,t.ecl)}
    const L=this.lots.mine;if(L)for(const m of this.mines){const d=hypot(m.x-c.x,m.z-c.z);if(d>90)continue;const n=normaleDe(HS,m.x,m.z,T1,.5);QA.setFromUnitVectors(HAUT,n);L[d<20?0:1].ajoute(m.x,m.y,m.z,1.25,QA.x,QA.y,QA.z,QA.w,16777215,0,m.g*.1,-1,0,0,0,(m.t*1.4|0)%2?3:.4)}
    for(const k in this.lots)for(const l of this.lots[k])l.fin();
  }
}
// L'apercu : l'ouvrage lui-meme, en lumiere, a sa vraie place. Pour la terre, le sol tel qu'il sera
class Spectre{
  constructor(){this.c={};this.u={co:{value:new T.Color()}};this.m=new T.ShaderMaterial({transparent:true,depthWrite:false,side:T.DoubleSide,uniforms:{...U,...this.u},glslVersion:T.GLSL3,vertexShader:'out vec3 w,n;void main(){vec4 p=modelMatrix*vec4(position,1.);w=p.xyz;n=normalize(mat3(modelMatrix)*normal);gl_Position=projectionMatrix*viewMatrix*p;}',
      fragmentShader:'in vec3 w,n;uniform vec3 co;uniform float temps;layout(location=0) out vec4 S;void main(){vec3 v=normalize(cameraPosition-w);float f=1.-abs(dot(normalize(n),v)),b=.5+.5*sin(w.y*21.-temps*5.),k=.16+.62*f*f+.10*b;S=vec4(co*(.55+1.1*f),k);}'});
    const n=this.n=36,P=new Float32Array((n+1)*(n+1)*3),I=[];for(let j=0;j<n;j++)for(let i=0;i<n;i++){const a=i+j*(n+1);I.push(a,a+n+1,a+n+2,a,a+n+2,a+1)}const g=new T.BufferGeometry();g.setAttribute('position',new T.BufferAttribute(P,3));g.setAttribute('part',new T.BufferAttribute(new Float32Array((n+1)*(n+1)),1));g.setIndex(I);this.terre=new T.Mesh(g,new T.ShaderMaterial({transparent:true,depthWrite:false,depthTest:true,side:T.DoubleSide,uniforms:{...U,...this.u},glslVersion:T.GLSL3,vertexShader:'in float part;out vec3 w;out float pa;void main(){w=position;pa=part;gl_Position=projectionMatrix*viewMatrix*vec4(position,1.);}',
      fragmentShader:'in vec3 w;in float pa;uniform vec3 co;layout(location=0) out vec4 S;void main(){if(pa<.012)discard;vec2 g=abs(fract(w.xz)-.5),d=fwidth(w.xz);float l=max(smoothstep(.5-d.x*1.4,.5,g.x),smoothstep(.5-d.y*1.4,.5,g.y)),h=abs(fract(w.y*2.)-.5),e=smoothstep(.5-fwidth(w.y)*2.6,.5,h);S=vec4(co*(.6+.7*max(l,e)),.13+.5*max(l*.6,e));}'}));this.terre.frustumCulled=false;this.terre.visible=false;this.terre.renderOrder=20;G_R.fx.add(this.terre)}
  // Un modele n'est monte qu'une fois : ses vrais morceaux, en niveau leger
  de(k){if(this.c[k])return this.c[k];const g=new T.Group(),D=DEFENSES[k],me=(n,x,y,z,a,e=1)=>{const m=M[n];if(!m)return;const l=m.lods[min(1,m.lods.length-1)],b=new T.BufferGeometry();b.setIndex(l.index);b.setAttribute('position',l.a.position);b.setAttribute('normal',l.a.normal);const q=new T.Mesh(b,this.m);q.position.set(x,y,z);q.rotation.y=a;q.scale.setScalar(e);q.frustumCulled=false;q.renderOrder=20;g.add(q)};
    if(D.bat)for(const [n,x,y,z,a] of G_FORT.plan(k))me(n,x,y,z,a);else if(k==='mine')for(const [a,b] of QUATRE)me('mine',a,0,b,0,1.25);else me(D.n||ALLIES[k].mod,0,0,0,0);g.visible=false;G_R.fx.add(g);return this.c[k]=g}
  cacher(){this.terre.visible=false;for(const k in this.c)this.c[k].visible=false}
  montrer(k,p,a,ok){this.u.co.value.setHex(ok?0x6fdcff:0xff4a30);if(!DEFENSES[k].terre){const g=this.de(k);g.visible=true;g.position.set(p.x,DEFENSES[k].bat?sol(p.x,p.z)+(p.h||0):p.y,p.z);g.rotation.y=a;return}
    const n=this.n,L=k==='butte'?26:19,A=this.terre.geometry.attributes.position,t=A.array,FA=this.terre.geometry.attributes.part,F=G_BASE.forme(k,p.x,p.z,a),yt=lireG(H0,p.x,p.z)+G_BASE.HT[k];for(let j=0,o=0;j<=n;j++)for(let i=0;i<=n;i++,o+=3){const X=p.x+(i/n-.5)*L,Z=p.z+(j/n-.5)*L,f=F(X,Z),y=sol(X,Z);FA.array[o/3]=f;t[o]=X;t[o+1]=f>.01?(k==='butte'?max(y,mix(y,yt,f)):min(y,mix(y,yt,f)))+.06:y+.02;t[o+2]=Z}A.needsUpdate=FA.needsUpdate=true;this.terre.material.depthTest=k==='butte';this.terre.visible=true}
}
const PROIES=new Uint8Array(CN4*CN4);let G_TOURS=null;

// ===== 76-lointains.js
// Les geants du bout de la plaine : le planeur et sa volee, l'arpenteur, l'echine. Rien n'y tourne en rond comme une image : le poids, le vent et le sol commandent.
const rondF=p=>p-floor(p);
// ---------- Le vol. Une bete pour toutes les tailles : le corps est le modele 'planeur', e son echelle
// Course de l'aile, de 1 (haut) a -1 (bas). L'abattee est un peu plus longue que la remontee
const BAT_D=.55,bat=p=>{p=rondF(p);return p<BAT_D?cos(PI*p/BAT_D):-cos(PI*(p-BAT_D)/(1-BAT_D))},
  // Effort : 1 au milieu de l'abattee, -0,6 au milieu de la remontee
  effort=p=>{p=rondF(p);return p<BAT_D?sin(PI*p/BAT_D):-.6*sin(PI*(p-BAT_D)/(1-BAT_D))},
  // Repli du poignet : seulement pendant la remontee, ouvert avant le sommet
  repli=p=>{p=rondF(p)-(BAT_D-.05);if(p<0||p>.46)return 0;const s=sin(PI*pow(p/.46,.86));return s*s};
class Oiseau{
  constructor(e,v,per){this.e=e;this.V=v;this.per=per;this.P=new Pose('planeur');this.g=random()*99;this.poser(0,200,0,0)}
  poser(x,y,z,cap){this.x=x;this.y=y;this.z=z;this.cap=cap;this.vy=0;this.ay=0;this.w=0;this.aw=0;this.vx=sin(cap)*this.V;this.vz=cos(cap)*this.V;this.ph=.8;this.A=0;this.nb=0;this.tg=hasard(1,6);this.t=random()*50;this.roul=0;this.tang=0;this.c1=this.c2=this.c3=cap;this.p1=this.p2=this.p3=0;this.rg=0}
  // Une serie de battements, puis un long plane. eff : 0 il se laisse porter, 1 il monte
  rythme(dt,eff){
    this.t+=dt;this.A+=((this.nb>0?1:0)-this.A)*vers(this.nb>0?2.4/this.per*2:1.5/this.per*2,dt);
    if(this.A>.004){const a=this.ph;this.ph=rondF(a+dt/this.per*(.86+.14*this.A));if(a<.80&&this.ph>=.80&&this.nb>0&&--this.nb===0)this.tg=eff>.5?hasard(.8,1.6)*this.per:hasard(2.2,4.6)*this.per}
    if(this.nb<=0&&(this.tg-=dt*(eff<0?.25:1+eff))<0){this.nb=eff>.5?4+floor(random()*4):2+floor(random()*4);if(this.A<.03)this.ph=.80}
  }
  // Virage et montee lisses : la commande passe par deux filtres, le roulis suit la courbure
  piloter(dt,capV,altV,wm,vm){
    const k=1.1,wv=lim(angle(capV-this.cap)*.42,-wm,wm),yv=lim((altV-this.y)*(altV<this.y-60?.11:.055),-vm*1.25,vm);
    this.aw+=((wv-this.w)*k*k-2*k*this.aw)*dt;this.w+=this.aw*dt;this.ay+=((yv-this.vy)*.36-1.2*this.ay)*dt;this.vy+=this.ay*dt;
    this.cap=angle(this.cap+this.w*dt);const h=sqrt(max(1,this.V*this.V-this.vy*this.vy))*dt;this.x+=sin(this.cap)*h;this.z+=cos(this.cap)*h;this.y+=this.vy*dt;
  }
  suivreCorps(dt){
    const r=-lim(Math.atan(this.V*this.w/9.8*1.55),-.92,.92);this.roul+=(r-this.roul)*vers(2.2,dt);const t=-Math.asin(lim(this.vy/this.V,-.6,.6));this.tang+=(t-this.tang)*vers(1.6,dt);
    // La queue apprend le virage apres le corps, troncon par troncon
    const q=2.6/pow(this.per/2,.5);this.c1+=angle(this.cap-this.c1)*vers(q,dt);this.c2+=angle(this.c1-this.c2)*vers(q*.8,dt);this.c3+=angle(this.c2-this.c3)*vers(q*.62,dt);this.p1+=(this.tang-this.p1)*vers(q,dt);this.p2+=(this.p1-this.p2)*vers(q*.8,dt);this.p3+=(this.p2-this.p3)*vers(q*.62,dt);
  }
  animer(){
    const P=this.P.repos(),A=this.A,p=this.ph,t=this.t,g=this.g,G=1-A,ch=1/max(.6,cos(this.roul))-1,pl=lim(-this.vy/this.V*2.2,0,.5),vd=this.V*.0014;
    // Plane : aile en M, bouts releves par la charge, petites corrections ; il se ramasse un peu quand il descend
    const n1=.018*sin(t*.61+g)+.010*sin(t*1.37+g*2),n2=.030*sin(t*.83+g*3)+.016*sin(t*1.9+g),dr=lim(this.aw*1.6,-.09,.09);
    const h1=bat(p),h2=bat(p-.045),h3=bat(p-.105),h4=bat(p-.175),r1=repli(p),r2=repli(p-.035),r3=repli(p-.075),e1=effort(p),e2=effort(p-.05),e3=effort(p-.10);
    const f1=.10+.45*h1,f2=.10+.56*h2,f3=.08+.64*h3,f4=.05+.71*h4;
    for(let c=0;c<2;c++){const s=c?-1:1,d=OS_AILE[c],k=n2*(c?1:.8)+s*dr,m=.03*sin(t*.47+g+c*2.1),
      z1=G*(.075+n1+ch*.10+s*dr*.5-pl*.10)+A*f1,z2=G*(.03+ch*.06-pl*.22)+A*(f2-f1-.26*r1),z3=G*(.045+k*.6+ch*.10-pl*.26)+A*(f3-f2-.42*r2),z4=G*(.10+k+ch*.14-pl*.10)+A*(f4-f3-.34*r3);
      P.tourne(d[0],G*.02+A*.09*e1,s*(G*pl*.10+A*.09*r1),s*z1);P.tourne(d[1],A*.05*e2,s*(-G*pl*.18-A*.17*r1),s*z2);P.tourne(d[2],G*(-.03+m-s*dr*.8)+A*.12*e2,s*(G*(pl*.62+.05)+A*.50*r2),s*z3);P.tourne(d[3],G*(-.05+m-s*dr)+A*.15*e3,s*(G*(.03+pl*.2)+A*.27*r3),s*z4)}
    // Le corps monte quand l'aile appuie et s'enfonce quand elle remonte ; le cou rattrape l'ecart, la tete reste ou elle etait
    const H=-3.6*A*bat(p-.13)+.5*G*sin(t*.55+g),tb=-.045*A*e2-.02,co=-this.roul,la=lim(this.w*(1.1+this.V*.02),-.42,.42);
    P.l[0].setFromEuler(EUL.set(tb,0,.012*G*sin(t*.4+g),'YXZ'));P.d[0].set(0,H,.6*A*e2);
    const nk=lim(H/21,-.2,.2);P.tourne('cou',nk-tb*.6-this.tang*.30,la*.45,co*.34);P.tourne('tete',-nk-tb*.5-this.tang*.35+.05,la*.55+.05*sin(t*.23+g),co*.46);
    // La traine : meme mouvement que le corps, en retard de troncon en troncon
    const q1=angle(this.c1-this.cap),q2=angle(this.c2-this.c1),q3=angle(this.c3-this.c2),L=lim;
    P.tourne('queue1',.02-A*.075*effort(p-.20)+L(this.p1-this.tang,-.3,.3),L(q1*.75,-.4,.4)+.020*sin(t*.7+g),co*.16);P.tourne('queue2',.01-A*.095*effort(p-.31)+L(this.p2-this.p1,-.3,.3),L(q2*.85,-.4,.4)+.035*sin(t*.7+g-.8),co*.12);P.tourne('queue3',-A*.12*effort(p-.43)+L(this.p3-this.p2,-.3,.3),L(q3,-.4,.4)+.05*sin(t*.7+g-1.7),0);
    return P.calcul().ecrire();
  }
  dessiner(L,c,f){
    const dx=this.x-c.x,dy=this.y-c.y,dz=this.z-c.z,d=hypot(dx,dy,dz)||1,R=80*this.e;this.dc=d;if(dx*f.x+dy*f.y+dz*f.z<-R-8&&this.e<.5)return;this.animer();
    const q=d/this.e;QA.setFromEuler(EUL.set(this.tang-.03,this.cap,this.roul,'YXZ'));L[min(L.length-1,q<520?0:q<1700?1:2)].ajoute(this.x,this.y,this.z,this.e,QA,this.P.ligne,1,0,0,this.g%1,0,.6,0)}
}
const OS_AILE=[['g1','g2','g3','g4'],['d1','d2','d3','d4']];
// Le grand : il rode a l'ecart, prend parfois une ascendance, et de temps en temps passe bas au-dessus du camp
class Planeur extends Oiseau{
  constructor(){super(1,31,6.2);this.placer()}
  placer(){const a=hasard(3.0,4.85),R=hasard(760,980);this.poser(sin(a)*R,Y0+hasard(190,260),-cos(a)*R,0);this.cap=this.c1=this.c2=this.c3=atan2(cos(a),sin(a));this.a=a;this.y=max(this.y,this.relief()+130);this.et='rode';this.tp=hasard(30,50);this.ta=hasard(70,120);this.cri=hasard(14,30);this.but()}
  but(){let y=0;for(let q=0;q<7;q++){this.a+=hasard(.5,.9)*(this.sens??=random()<.5?1:-1);const R=hasard(480,960)-q*50;this.bx=sin(this.a)*R;this.bz=-cos(this.a)*R;y=this.crete(this.bx,this.bz);if(y<Y0+150)break}this.by=max(Y0+hasard(150,300),y+105)}
  crete(bx,bz){let y=0;for(let k=1;k<=9;k++){const x=mix(this.x,bx,k/8),z=mix(this.z,bz,k/8);y=max(y,sol(x,z),sol(x+70,z),sol(x-70,z),sol(x,z+70),sol(x,z-70))}return y}
  // Sol le plus haut sur les huit cents metres qui viennent
  relief(D=840){let m=sol(this.x,this.z);const s=sin(this.cap),c=cos(this.cap);for(let d=120;d<=D;d+=120)m=max(m,sol(this.x+s*d,this.z+c*d),sol(this.x+s*d+c*70,this.z+c*d-s*70),sol(this.x+s*d-c*70,this.z+c*d+s*70));return m}
  // Aligne un passage : l'ombre, plutot que la bete, traverse le camp quand le soleil est assez haut
  passer(){const d=U.soleilDir.value,h=108,k=d.y>.30?h/d.y:0,ox=lim(d.x*k,-190,190)*.8,oz=lim(d.z*k,-190,190)*.8,a=atan2(ox-this.x,oz-this.z);this.et='passe';this.px=ox;this.pz=oz;this.tq=0;this.crie=0;this.crP=this.crete(ox,oz)}
  maj(dt){
    this.tr=(this.tr||0)-dt;if(this.tr<0){this.tr=.7;this.rg=this.relief(this.et==='passe'?max(120,hypot(this.px-this.x,this.pz-this.z)+60):840)}let bx=this.bx,bz=this.bz,by=max(this.by,this.rg+115),wm=.085,vm=3.4,eff=this.vy>1.2?1:0;
    const dc=hypot(this.x,this.z);
    if(this.et==='rode'){this.tp-=dt;this.ta-=dt;if(hypot(bx-this.x,bz-this.z)<270)this.but();if(this.tp<0&&dc>620&&dc<1150&&this.y-Y0<330&&this.crete(0,0)<Y0+75)this.passer();else if(this.ta<0&&this.tp>40&&dc>420&&dc<900&&this.rg<Y0+130){this.et='spire';this.tc=0;this.sp=sign(this.w||1);this.nb=min(this.nb,1)}}
    else if(this.et==='spire'){this.tc+=abs(this.w)*dt;eff=-1;bx=this.x+sin(this.cap+this.sp*1.2)*200;bz=this.z+cos(this.cap+this.sp*1.2)*200;by=min(Y0+430,this.y+90);wm=.155;vm=3.0;if(this.tc>TAU*2.4||this.y>Y0+415){this.et='rode';this.ta=hasard(130,220);this.a=atan2(this.x,-this.z);this.but()}}
    else{const a=hypot(this.px-this.x,this.pz-this.z);this.tq+=dt;bx=this.px;bz=this.pz;by=max(Y0+100,this.rg+62);eff=-.6;if(a<520&&!this.crie){this.crie=1;G_SON?.a('geant_appel',this.x,this.y,this.z,.75,1.42)}
      // Passe : il reprend de la hauteur du cote de la plaine, a grands coups d'aile
      if(a<70||this.tq>75){this.et='rode';this.tp=hasard(110,190);this.ta=max(this.ta,30);this.a=atan2(this.x,-this.z);this.but();this.nb=max(this.nb,4)}vm=6.4;wm=.10}
    if(this.et!=='passe'&&this.y<this.rg+110||this.y<this.rg+50){vm=max(vm,8.5);by=max(by,this.rg+150);eff=1}this.piloter(dt,atan2(bx-this.x,bz-this.z),by,wm,vm);this.suivreCorps(dt);const p0=this.ph;this.rythme(dt,eff);
    // Un battement s'entend : le son part avec l'abattee
    if(this.ph<p0&&this.A>.3)G_SON?.a(SONS.grand_vol?'grand_vol':'vent_crete',this.x,this.y,this.z,.5+.7*this.A,1);
    if((this.cri-=dt)<0){this.cri=hasard(55,110);if(this.et!=='passe')G_SON?.a('geant_appel',mix(this.x,G_J.p.x,.25),this.y,mix(this.z,G_J.p.z,.25),.42,1.42)}
    // Le souffle : le vent se leve sous lui, et chaque abattee couche la poussiere
    const J=G_J.p,dj=hypot(this.x-J.x,this.z-J.z),b=this.y-Y0;if(dj<330&&b<190){const f=(1-dj/330)*(1-rampe(b,110,190)),e=this.A*max(0,effort(this.ph));G_SON?.boucle('vent_crete',f*(.9+.9*e),.72);if(random()<dt*60*f*(.35+e)){const a=random()*TAU,r=hasard(4,58),x=mix(this.x,J.x,.35)+cos(a)*r,z=mix(this.z,J.z,.35)+sin(a)*r,s=sin(this.cap),c=cos(this.cap);G_FX.p(FUMEE,x,sol(x,z)+.4,z,s*9+cos(a)*5,hasard(.3,1.4),c*9+sin(a)*5,hasard(1.6,3.2),.8,hasard(3.5,7),.42,.34,.24,.20,.7,-.05,0,1)}}
  }
}
// La volee : un meneur, et ceux qui suivent sa trace avec du retard, chacun a sa place et a son rythme
const TRACE=256,TPAS=3;
class Volee{
  constructor(){this.M=new Oiseau(.23,19,2.35);this.S=Array.from({length:7},(_,i)=>{const e=hasard(.135,.205),o=new Oiseau(e,19,2.35*sqrt(e/.23)*hasard(.94,1.08));o.rang=i;return o});this.tx=new Float32Array(TRACE);this.ty=new Float32Array(TRACE);this.tz=new Float32Array(TRACE);this.placer()}
  placer(){const a=hasard(2.6,5.2),R=hasard(430,640),M=this.M;M.poser(sin(a)*R,Y0+hasard(80,130),-cos(a)*R,a);this.a=a;this.r=0;this.k=0;const s=sin(a),c=cos(a);for(let i=0;i<TRACE;i++){const u=(TRACE-1-i)*TPAS;this.tx[i]=M.x-s*u;this.ty[i]=M.y;this.tz[i]=M.z-c*u}this.k=TRACE-1;this.S.forEach(o=>{o.poser(0,0,0,a);this.place(o,0);o.x=PL_.x;o.y=PL_.y;o.z=PL_.z});this.but()}
  but(){this.a+=hasard(.5,1.1)*(this.sens??=random()<.5?1:-1);if(random()<.16)this.sens*=-1;const R=hasard(280,680),M=this.M;this.bx=sin(this.a)*R;this.bz=-cos(this.a)*R;let y=Y0+hasard(66,150);for(let k=1;k<=6;k++)y=max(y,sol(mix(M.x,this.bx,k/6),mix(M.z,this.bz,k/6))+58);this.by=y}
  // La place du suiveur : un point de la trace, decale de cote et en hauteur ; l'ecart respire lentement
  place(o){const i=o.rang,t=this.M.t,l=17+i*13+6*sin(t*.11+o.g),q=lim((l+this.r)/TPAS,0,TRACE-3),n=floor(q),u=q-n,a=(this.k-n+TRACE)%TRACE,b=(a-1+TRACE)%TRACE,x=mix(this.tx[a],this.tx[b],u),y=mix(this.ty[a],this.ty[b],u),z=mix(this.tz[a],this.tz[b],u);let dx=this.tx[a]-this.tx[b],dz=this.tz[a]-this.tz[b];const h=hypot(dx,dz)||1;dx/=h;dz/=h;const s=(i%2?-1:1)*(17+i*6)*(1+.30*sin(t*.17+o.g*2))+4*sin(t*.31+o.g*5);PL_.x=x+dz*s;PL_.z=z-dx*s;PL_.y=y+7*sin(t*.23+o.g*3)+3*sin(t*.41+o.g)+(i%3-1)*5;PL_.u=dx;PL_.w=dz}
  maj(dt){
    const M=this.M;this.tr=(this.tr||0)-dt;if(this.tr<0){this.tr=.6;let m=sol(M.x,M.z);const s=sin(M.cap),c=cos(M.cap);for(let d=70;d<=560;d+=70)m=max(m,sol(M.x+s*d,M.z+c*d),sol(M.x+s*d+c*45,M.z+c*d-s*45),sol(M.x+s*d-c*45,M.z+c*d+s*45));M.rg=m;if(m>Y0+130&&hypot(M.x,M.z)>380){this.a=atan2(M.x,-M.z)+this.sens*.5;this.bx=sin(this.a)*320;this.bz=-cos(this.a)*320}}
    if(hypot(this.bx-M.x,this.bz-M.z)<130)this.but();M.piloter(dt,atan2(this.bx-M.x,this.bz-M.z),max(this.by,M.rg+50),.17,4.2);M.suivreCorps(dt);M.rythme(dt,M.vy>.8?1:0);
    this.r+=M.V*dt;while(this.r>=TPAS){this.r-=TPAS;this.k=(this.k+1)%TRACE;this.tx[this.k]=M.x;this.ty[this.k]=M.y;this.tz[this.k]=M.z}
    const k=.85;for(const o of this.S){this.place(o);const vx=PL_.u*M.V,vz=PL_.w*M.V,c0=o.cap;o.vx+=((PL_.x-o.x)*k*k+(vx-o.vx)*2*k)*dt;o.vz+=((PL_.z-o.z)*k*k+(vz-o.vz)*2*k)*dt;o.ay=((PL_.y-o.y)*.5-o.vy*1.5);o.vy+=o.ay*dt;o.x+=o.vx*dt;o.z+=o.vz*dt;o.y+=o.vy*dt;o.cap=atan2(o.vx,o.vz);const w=angle(o.cap-c0)/max(dt,.001);o.aw=(w-o.w)*1.4;o.w+=(w-o.w)*vers(2.2,dt);o.suivreCorps(dt);o.rythme(dt,o.vy>.9||M.nb>2&&o.rang<4&&o.tg>1&&random()<dt*.6?(o.nb||(o.tg=min(o.tg,.2)),1):0)}
  }
}
const PL_={x:0,y:0,z:0,u:0,w:0},AV_=new V3();
// ---------- L'arpenteur. Six pieds plantes : un pied au sol ne bouge plus d'un millimetre, tout le reste s'arrange autour
// Ordre de marche : une vague de l'arriere vers l'avant de chaque cote, les deux cotes jamais tout a fait opposes
const PH_=[.655,.175,.330,.835,.0,.480],AR_={x:0,z:0};
class Arpenteur{
  constructor(){
    if(M.arpenteur.os.noms.length<21)filamenter();const o=M.arpenteur.os,pt=M.arpenteur.points;this.P=new Pose('arpenteur');this.o=o;this.i=[0,1,2,3,4,5].map(i=>[o.i['h'+i],o.i['t'+i],o.i['p'+i]]);
    this.F=this.i.map(([h,t,p],i)=>{const H_=o.p[h],K=o.p[t],C=o.p[p],R=pt['pied_'+i],a=new V3().subVectors(C,H_).normalize(),pole=new V3().subVectors(K,H_);pole.addScaledVector(a,-pole.dot(a)).normalize();
      return {i,x:0,y:0,z:0,ax:0,ay:0,az:0,bx:0,by:0,bz:0,u:-1,du:0,T:3,ph:PH_[i]+autour0(.018),R:R.clone(),C,rel:new V3().subVectors(C,R),dir:new V3().subVectors(R,C).normalize(),pole,l:H_.distanceTo(K)+K.distanceTo(C),l3:C.distanceTo(R),mn:abs(H_.distanceTo(K)-K.distanceTo(C))*1.03,hx:R.x*1.02,hz:R.z*.96}});
    // Silhouette : corps, tete, puis hanche-genou, genou-cheville, cheville-pied ; sept nombres par troncon
    this.sg=new Float32Array(20*7);this.rs=[10.5,6.5];this.fi=o.noms.map((n,i)=>/^f/.test(n)?i:-1).filter(i=>i>=0);
    // Boucle : la plaine au sud et a l'ouest a l'aller, derriere les mesas au retour. Que du plat : il ne grimpe pas
    const W=[[400,870],[220,855],[0,870],[-230,840],[-410,740],[-515,600],[-570,455],[-660,350],[-780,300],[-880,335],[-960,430],[-1050,510],[-1125,650],[-1145,880],[-1095,1180],[-1050,1480],[-900,1710],[-640,1800],[-380,1790],[-130,1760],[30,1660],[65,1480],[90,1290],[200,1160],[370,1085],[475,970]],n=W.length,N=this.N=512,X=[],Z=[],S=[0];
    for(let i=0;i<n*24;i++){const k=floor(i/24),t=i/24-k,p=q=>W[(k+q+n)%n],c=j=>{const a=p(-1)[j],b=p(0)[j],d=p(1)[j],e=p(2)[j];return .5*(2*b+(d-a)*t+(2*a-5*b+4*d-e)*t*t+(3*b-a-3*d+e)*t*t*t)};X.push(c(0));Z.push(c(1));if(i)S.push(S[i-1]+hypot(X[i]-X[i-1],Z[i]-Z[i-1]))}
    this.L=S[S.length-1]+hypot(X[0]-X[X.length-1],Z[0]-Z[Z.length-1]);this.rx=new Float32Array(N);this.rz=new Float32Array(N);for(let i=0,j=0;i<N;i++){const s=i/N*this.L;while(j<S.length-1&&S[j+1]<s)j++;const b=(j+1)%X.length,l=(j+1<S.length?S[j+1]:this.L)-S[j]||1,u=(s-S[j])/l;this.rx[i]=mix(X[j],X[b],u);this.rz[i]=mix(Z[j],Z[b],u)}
    this.p={x:0,z:0};this.t=hasard(0,40);this.placer();
  }
  // Point de la boucle a s metres du depart
  sur(s,o){const u=((s/this.L)%1+1)%1*this.N,i=floor(u)%this.N,j=(i+1)%this.N,k=u-floor(u);o.x=mix(this.rx[i],this.rx[j],k);o.z=mix(this.rz[i],this.rz[j],k);return o}
  placer(s=hasard(60,1150)){
    this.s=s+95;this.sur(s,this.p);this.sur(s+30,AR_);this.cap=atan2(AR_.x-this.p.x,AR_.z-this.p.z);this.humeur='calme';this.v=7.4;this.w=0;this.ph=random();this.off=0;this.tOff=99;this.tH=0;this.fr=0;this.frT=0;this.vo=0;this.detour=0;this.tD=0;this.cri=hasard(16,34);this.ty=this.tx=0;this.lx=this.lz=this.vlx=this.vlz=0;this.pi=this.ro=this.vpi=this.vro=0;this.vh=0;this.fx=this.fz=0;this.vfx=this.vfz=0;this.vieux=this.v;this.fre=1;
    const D=.27;for(const f of this.F){const u=rondF(this.ph+f.ph),S=78,av=u<D?28:(1-(u-D)/(1-D)-.5)*S*(1-D);this.maison(f,av,this.p.x,this.p.z,this.cap);f.x=f.bx;f.z=f.bz;f.y=sol(f.x,f.z);f.u=-1;f.du=0;f.fr=0;f.n=floor(this.ph+f.ph)}
    this.h=this.assise();
  }
  // Ou le pied devrait etre quand le corps est en (x,z), avance de av metres
  maison(f,av,x,z,cap){const s=sin(cap),c=cos(cap),lz=f.hz+av;f.bx=x+f.hx*c+lz*s;f.bz=z-f.hx*s+lz*c}
  assise(){let s=0,n=0;for(const f of this.F)if(f.u<0){s+=f.y;n++}return n?s/n:sol(this.p.x,this.p.z)}
  // Le joueur lui a tire dessus. Une fois : il le regarde. Encore : il vient
  offenser(){if(this.humeur==='vient'||this.tOff<1&&this.off)return;this.off++;this.tOff=0;if(this.off===1){this.humeur='regarde';this.tH=0;this.vu=0}else{this.humeur='vient';this.tH=0;this.fr=0;G_SON?.a('geant_appel',mix(this.p.x,G_J.p.x,.35),150,mix(this.p.z,G_J.p.z,.35),1.5,.82);G_SISMIQUE=max(G_SISMIQUE,.5)}}
  apaiser(){this.humeur='calme';this.fr=0;this.tH=0;let m=1e9,k=0;for(let i=0;i<this.N;i+=4){const d=hypot(this.rx[i]-this.p.x,this.rz[i]-this.p.z);if(d<m){m=d;k=i}}this.s=k/this.N*this.L+95}
  // Rayon contre la silhouette : le corps, la tete, et dix-huit troncons de pattes
  ligne(a,d,L){
    const ox=this.p.x-a.x,oy=this.h+100-a.y,oz=this.p.z-a.z,q=ox*d.x+oy*d.y+oz*d.z;if(q<-150||ox*ox+oy*oy+oz*oz-q*q>150*150)return -1;let b=-1;const S=this.sg;
    for(let k=0;k<20;k++){const o=k*7,ux=S[o+3]-S[o],uy=S[o+4]-S[o+1],uz=S[o+5]-S[o+2],wx=a.x-S[o],wy=a.y-S[o+1],wz=a.z-S[o+2],B=d.x*ux+d.y*uy+d.z*uz,C=ux*ux+uy*uy+uz*uz,D=d.x*wx+d.y*wy+d.z*wz,E=ux*wx+uy*wy+uz*wz,K=C-B*B;let v=K>1e-4?lim((E-B*D)/K,0,1):0,t=max(0,v*B-D);v=C>0?lim((E+t*B)/C,0,1):0;t=max(0,v*B-D);const x=wx+d.x*t-ux*v,y=wy+d.y*t-uy*v,z=wz+d.z*t-uz*v,r=S[o+6],e=x*x+y*y+z*z;if(e<r*r){const g=max(0,t-sqrt(r*r-e));if(g<=L&&(b<0||g<b))b=g}}
    return b}
  // Une direction ou le sol ne monte pas devant lui
  contourner(cv){let m=1e9,o=0;const y0=this.humeur==='calme'?min(this.h,Y0+6):this.h;for(const a of DET_){const c=cv+a;let q=abs(a)*26+abs(a-this.detour)*8;for(const d of [80,170,270]){const y=sol(this.p.x+sin(c)*d,this.p.z+cos(c)*d);q+=max(0,abs(y-y0)-10)*(1.2-d*.002)}if(q<m){m=q;o=a}}this.detour=o}
  lever(f,D,S,T){f.u=0;f.du=0;f.T=T;f.ax=f.x;f.ay=f.y;f.az=f.z;f.fige=0;this.viserPied(f,D,S)}
  viserPied(f,D,S){const r=(1-f.u)*f.T,ca=this.cap+this.w*(r+.25*(1-D)*S/max(this.v,3)),k=lim(this.v/3,0,1),av=max(0,this.v+lim(this.ac||0,-3,3)*(r*.5+.5))*r+(1-D)*S*.5*k,cm=(this.cap+ca)*.5+(abs(ca-this.cap)>PI?PI:0);
    this.maison(f,0,this.p.x+sin(cm)*av,this.p.z+cos(cm)*av,ca);f.by=sol(f.bx,f.bz);
    // Une marche trop haute, ou un ouvrage : il pose a cote
    if(f.u===0){f.dx=f.dz=0;if(abs(f.by-this.h)>17||dedans(f.bx,f.bz)&&G_FORT.autour(f.bx,f.bz,7).length){let m=abs(f.by-this.h)+60,x=f.bx,z=f.bz;for(let q=0;q<10;q++){const a=q*2.4,R=9+q*3,X=f.bx+cos(a)*R,Z=f.bz+sin(a)*R,y=sol(X,Z),e=abs(y-this.h)+R*.4+(dedans(X,Z)&&G_FORT.autour(X,Z,7).length?60:0);if(e<m){m=e;x=X;z=Z}}f.dx=x-f.bx;f.dz=z-f.bz}}
    f.bx+=f.dx;f.bz+=f.dz;f.by=sol(f.bx,f.bz)}
  touche(f,fort){
    const J=G_J.p,x=f.bx,z=f.bz,y=f.by,d=hypot(x-J.x,z-J.z),c=G_R.cam.position;f.u=-1;f.x=x;f.y=y;f.z=z;this.vh-=fort?5:1.5;this.vpi+=(f.hz>30?1:f.hz<-30?-1:0)*.006;this.vro-=sign(f.hx)*.006;
    const ve=this.humeur==='vient';if(d<2600)G_SISMIQUE=max(G_SISMIQUE,min(fort?1.5:1.1,(ve?105:62)/(d+70)+(d<1500?.05:0)));const k=d>200?.4:0;G_SON?.a('geant_pas',mix(x,c.x,k),y+4,mix(z,c.z,k),fort?1.5:.62+.5*exp(-d/260),ve?1.04:hasard(.9,1));if(d<120)G_FX.sec=max(G_FX.sec,(fort?1.3:.9)*(1-d/150));
    // Couronne de poussiere : elle part du pied, vite, puis traine
    const n=fort?26:d<500?17:12,g=fort?1.25:1;for(let i=0;i<n;i++){const a=(i+random())/n*TAU,v=hasard(11,24)*g;G_FX.p(FUMEE,x+cos(a)*4,y+1.2,z+sin(a)*4,cos(a)*v,hasard(1.5,6)*g,sin(a)*v,hasard(3.5,7.5),4*g,hasard(17,30)*g,.46,.37,.26,.34,1.15,-.12,0,1)}
    for(let i=0;i<(fort?10:5);i++)G_FX.p(FUMEE,x+autour0(5),y+2,z+autour0(5),autour0(3),hasard(6,15)*g,autour0(3),hasard(4,8),5,hasard(18,30)*g,.42,.33,.23,.26,.7,.5);
    if(d<420)for(let i=0;i<(fort?46:22);i++){const a=random()*TAU,v=hasard(4,15)*g;G_FX.p(DEBRIS,x+cos(a)*4,y+.8,z+sin(a)*4,cos(a)*v,hasard(7,20)*g,sin(a)*v,hasard(1.4,3),hasard(.12,.55),.1,.17,.135,.10,1,.12,22,0,1)}
    if(!fort&&dedans(x,z)){G_TERRAIN.creuser(x,z,4.6,.9);G_ESSAIM.zone(x,y,z,6.5,3000,{par:'colosse',brule:false,geants:false})}
  }
  maj(dt){
    this.t+=dt;this.tOff+=dt;this.tH+=dt;const J=G_J,p=this.p,jx=J.p.x-p.x,jz=J.p.z-p.z,dj=hypot(jx,jz),aj=atan2(jx,jz),H_=this.humeur;let S=78,D=.27,mx=2,vv=7.4*(1+.10*sin(this.ph*TAU*2+.6)),cv,wm=.045;
    if(H_==='calme'){while(hypot(this.sur(this.s,AR_).x-p.x,AR_.z-p.z)<95)this.s+=2;cv=atan2(AR_.x-p.x,AR_.z-p.z);if((this.cri-=dt)<0){this.cri=hasard(75,140);if(dj<1500)G_SON?.a('geant_appel',mix(p.x,J.p.x,.3),150,mix(p.z,J.p.z,.3),1)}if(this.off&&this.tOff>150)this.off=0;
      // Loin de sa boucle, il allonge le pas pour y retourner
      if(dj<420&&this.off){vv*=1.5;S=96}}
    else if(H_==='regarde'){vv=0;cv=abs(angle(aj-this.cap))>.75?aj:this.cap;if(this.v<.8&&!this.vu){this.vu=1;this.tH=0;G_SON?.a('geant_appel',mix(p.x,J.p.x,.35),150,mix(p.z,J.p.z,.35),1.25,.92)}if(this.vu&&this.tH>6||this.tH>16)this.apaiser()}
    else{D=.35;mx=3;wm=.16;cv=aj;const el=lim(this.v/30,0,1);S=mix(100,182,el);const but=dj-66;vv=min(9+this.tH*1.9,29,sqrt(max(0,2*2.6*but)));vv=min(vv,mix(29,8,rampe(abs(angle(aj-this.cap)),.25,1.0)));if(this.fr)vv=0;
      if(!this.fr&&dj<128&&this.v<13&&abs(angle(aj-this.cap))<.85)this.armer(jx*cos(this.cap)-jz*sin(this.cap)>0?0:1);if(J.mort&&!this.fr||this.tH>95&&!this.fr)this.apaiser()}
    if((this.tD-=dt)<0){this.tD=.45;this.contourner(cv)}cv+=this.detour*(H_==='vient'&&dj<230?0:1);
    // Vitesse et cap : une masse pareille ne change d'avis que lentement
    const ac=H_==='vient'?this.v<vv?2.1:6.5:1.5;this.v+=lim(vv-this.v,-ac*dt,ac*dt);const wv=lim(angle(cv-this.cap)*.5,-wm,wm)*(H_==='regarde'?.8:lim(this.v/3,.25,1));this.w+=(wv-this.w)*vers(1.2,dt);
    // Personne ne tire sur un pied plante : si une patte est au bout de sa course, le corps attend
    const s=sin(this.cap),c=cos(this.cap);let te=0;for(const f of this.F)if(f.u<0){const X=f.x-p.x,Z=f.z-p.z,lz=X*s+Z*c-f.hz,lx=X*c-Z*s-f.hx,q=hypot(lx,lz);f.te=q;if(lz<0)te=max(te,q)}const f0=1-rampe(te,66,100),fre=this.fre=te>104?0:(this.fre??1)+(f0-(this.fre??1))*vers(5,dt);
    this.cap=angle(this.cap+this.w*fre*dt);p.x+=sin(this.cap)*this.v*fre*dt;p.z+=cos(this.cap)*this.v*fre*dt;
    this.ph+=(this.v*fre+58*abs(this.w))/S*dt;let na=0;for(const f of this.F)if(f.u>=0)na++;
    const Ts=this.v>.5||abs(this.w)>.01?lim(D*S/max(this.v+58*abs(this.w),.1),H_==='vient'?1.45:2.7,4.2):3.4;
    for(const f of this.F){
      if(f.fr)continue;const n=floor(this.ph+f.ph);if(n!==f.n){f.n=n;if(f.u<0&&!f.du)f.du=.001}
      if(f.u<0){if(f.te>(H_==='vient'?64:46)&&this.v>1&&!f.du)f.du=.001;if(f.du)f.du+=dt*(1+f.te*.05);continue}
      f.u+=dt/f.T;if(f.u<.72)this.viserPied(f,D,S);if(f.u>=1){this.touche(f);continue}
      const u=f.u,uh=lim((u-.10)/.84,0,1),e=uh*uh*uh*(uh*(uh*6-15)+10),k=sin(PI*pow(u,1.32)),L=hypot(f.bx-f.ax,f.bz-f.az);f.x=mix(f.ax,f.bx,e);f.z=mix(f.az,f.bz,e);f.y=mix(f.ay,f.by,e)+k*min(38,13+L*.17);
    }
    // Celui qui attend depuis le plus longtemps, ou qui traine le plus loin, part le premier
    while(na<mx&&!this.fr){let m=null;for(const f of this.F)if(f.u<0&&f.du&&(!m||f.du>m.du)&&!this.voisin(f))m=f;if(!m)break;if(m.te>9||this.v>1){na++;this.lever(m,D,S,Ts*(1-.3*rampe(m.te,50,85)))}else m.du=0}
    if(this.fr)this.abattre(dt);
    this.porter(dt);
  }
  // Deux pattes voisines du meme cote ne quittent jamais le sol ensemble
  voisin(f){if(f.te>66)return false;for(const g of this.F)if(g.u>=0&&(g.i%2===f.i%2)&&abs(g.i-f.i)===2)return true;return false}
  // Le corps s'appuie sur les pieds qui portent : il penche vers eux, s'affaisse a chaque impact, et reprend lentement
  porter(dt){
    const s=sin(this.cap),c=cos(this.cap),p=this.p;let n=0,cx=0,cz=0,my=0;for(const f of this.F)if(f.u<0&&!f.fr){const X=f.x-p.x,Z=f.z-p.z;cx+=X*c-Z*s;cz+=X*s+Z*c;my+=f.y;n++}n=n||1;cx/=n;cz/=n;my/=n;let sy=0,sz=0,ry=0,rz=0;for(const f of this.F)if(f.u<0&&!f.fr){const X=f.x-p.x,Z=f.z-p.z,lx=X*c-Z*s-cx,lz=X*s+Z*c-cz;sy+=(f.y-my)*lz;sz+=lz*lz;ry+=(f.y-my)*lx;rz+=lx*lx}
    const ac=(this.v-this.vieux)/max(dt,.001);this.ac=ac;this.vieux=this.v;const k=1.15,res=(o,v,b)=>{this[v]+=((b-this[o])*k*k-1.55*k*this[v])*dt;this[o]+=this[v]*dt};
    const cr=this.humeur==='vient'?-7:-3;res('lx','vlx',lim(cx*.34,-9,9));res('lz','vlz',lim(cz*.16,-9,9));res('pi','vpi',lim(-sy/max(sz,900)*.7,-.14,.14)-lim(cz*.0030,-.05,.05)-lim(ac*.012,-.05,.05)+(this.fr?-.10*rampe(this.frT,0,1.2)*(this.frap?-.8:1):0));res('ro','vro',lim(ry/max(rz,900)*.7,-.12,.12)-lim(cx*.0042,-.075,.075));
    this.vh+=((my+cr-this.h)*1.3-1.7*this.vh)*dt;this.h+=this.vh*dt;
    // Filaments : ils trainent derriere, et le vent les prend
    this.vfx+=((-ac*.06+this.vlz*.03-this.v*.006-this.fx)*.55-.5*this.vfx)*dt;this.fx+=this.vfx*dt;this.vfz+=((-this.vlx*.035-this.w*1.4-this.fz)*.55-.5*this.vfz)*dt;this.fz+=this.vfz*dt;
    // La tete : elle balaie le sol en marchant, ou elle fixe
    let ty=.27*sin(this.t*.083)+.10*sin(this.t*.21),tx=.09*sin(this.t*.117)+.05*sin(this.ph*TAU);if(this.humeur!=='calme'){const X=G_J.p.x-p.x,Z=G_J.p.z-p.z,lx=X*c-Z*s,lz=X*s+Z*c-41,d=hypot(lx,lz);ty=lim(atan2(lx,lz),-1.15,1.15);tx=lim(atan2(this.h+92-G_J.p.y,d)-.99,-.95,.45)}const r=this.humeur==='calme'?.35:.85;this.ty+=(ty-this.ty)*vers(r,dt);this.tx+=(tx-this.tx)*vers(r,dt);
  }
  // Le coup : la patte avant se leve au-dessus de lui, hesite, tombe
  armer(i){const f=this.F[i];if(f.u>=0)return;this.fr=1;this.frT=0;this.frap=0;f.fr=1;f.ax=f.x;f.ay=f.y;f.az=f.z;this.fp=f;f.u=.01;G_SON?.a('geant_appel',this.p.x,this.h+80,this.p.z,1.3,1.12)}
  abattre(dt){const f=this.fp,J=G_J.p,t=this.frT+=dt,s=sin(this.cap),c=cos(this.cap);
    if(t<1.75){const X=J.x+G_J.v.x*.25-this.p.x,Z=J.z+G_J.v.z*.25-this.p.z,hx=sign(f.hx)*8,hz=28;let lx=X*c-Z*s-hx,lz=max(X*s+Z*c-hz,22);const d=hypot(lx,lz),m=min(1,122/d);lx=lx*m+hx;lz=lz*m+hz;const bx=this.p.x+lx*c+lz*s,bz=this.p.z-lx*s+lz*c;f.bx=bx;f.bz=bz;f.by=sol(bx,bz);const u=doux(t/1.35);f.x=mix(f.ax,bx,u);f.z=mix(f.az,bz,u);f.y=mix(f.ay,f.by+66,doux(t/1.25))+4*sin(t*2.2)*u;return}
    if(!this.frap){const u=min(1,(t-1.75)/.42);f.x+=(f.bx-f.x)*u;f.z+=(f.bz-f.z)*u;f.y=mix(f.by+66,f.by,u*u*u);if(u>=1){this.frap=1;f.u=-1;this.touche(f,1);
G_J.ecraser?.(f.bx,f.bz)}return}
    if(t>3.9){f.fr=0;f.n=floor(this.ph+f.ph);this.apaiser();this.off=1;this.tOff=0}}
  // Du monde vers le modele, puis hanche, genou, cheville ; le tarse ferme la chaine exactement sur le pied
  poser(){
    const P=this.P.repos(),s=sin(this.cap),c=cos(this.cap),t=this.t,p=this.p,h=this.h;P.l[0].setFromEuler(EUL.set(this.pi,.02*sin(this.ph*TAU),this.ro,'YXZ'));P.d[0].set(this.lx,0,this.lz);P.tourne('tete',this.tx-this.pi*.6,this.ty,-.16*this.ty);
    for(let k=0;k<this.fi.length;k++){const g=k%4,n=(k-g)/4,a=(n+1)*.5;P.l[this.fi[k]].setFromEuler(EUL.set(lim(this.fx*a,-.35,.35)-(n?0:this.pi)+(.022+.018*n)*sin(t*.47+g*1.7-n*.9),0,lim(this.fz*a,-.3,.3)-(n?0:this.ro)+(.020+.020*n)*sin(t*.39+g*2.3-n*.9),'YXZ'))}
    P.calcul();const S=this.sg,O=(o,v)=>{S[o]=p.x+v.x*c+v.z*s;S[o+1]=h+v.y;S[o+2]=p.z-v.x*s+v.z*c};let mal=0;
    for(const f of this.F){const [ih,it,ip]=this.i[f.i],X=f.x-p.x,Z=f.z-p.z,A=P.p[ih],G=AP1.set(X*c-Z*s,f.y-h-.8,X*s+Z*c);
      // Le tarse suit la jambe : couche vers l'avant quand le corps est passe, la pointe pend quand le pied quitte le sol
      const dz=G.z-f.R.z,u=f.u;let an=lim(-dz*.0052,-.42,.42);if(u>=0&&!f.fr)an+=1.25*sin(PI*min(1,u*1.10))*(1-u*.35);if(f.fr&&!this.frap)an=-.10;const C=AP2.copy(f.rel).applyAxisAngle(AXX,an).setLength(f.l3).add(G),d0=C.distanceTo(A),mx=f.l*.994,mn=f.mn;
      // Trop loin ou trop pres de la hanche : le tarse bascule vers elle, ou s'en ecarte, jusqu'a ce que la jambe tienne
      if(d0>mx||d0<mn){const D=AP3.subVectors(A,G),dg=D.length(),b=d0>mx?mx:mn,co=lim((dg*dg+f.l3*f.l3-b*b)/(2*dg*f.l3),-1,1);D.multiplyScalar(1/dg);C.sub(G).addScaledVector(D,-C.dot(D));if(C.lengthSq()<1e-6)C.set(0,0,1).addScaledVector(D,-D.z);C.setLength(f.l3*sqrt(1-co*co)).addScaledVector(D,f.l3*co).add(G)}
      const E=P.ik('h'+f.i,'t'+f.i,f.C,C,f.pole);P.p[ip].copy(E);AP3.subVectors(G,E);const e=abs(AP3.length()-f.l3);if(e>mal)mal=e;P.q[ip].setFromUnitVectors(f.dir,AP3.normalize());
      let o=(2+f.i*3)*7;O(o,A);O(o+3,P.p[it]);S[o+6]=4;o+=7;O(o,P.p[it]);O(o+3,E);S[o+6]=3.2;o+=7;O(o,E);O(o+3,G);S[o+6]=2.8}
    O(0,P.point('corps',CO_[0],AP1));O(3,P.point('corps',CO_[1],AP1));S[6]=11;O(7,P.point('tete',CO_[2],AP1));O(10,P.point('tete',CO_[3],AP1));S[13]=7;this.mal=mal;
    return P.ecrire();
  }
}
const AP1=new V3(),AP2=new V3(),AP3=new V3(),DET_=[0,.35,-.35,.7,-.7,1.05,-1.05],CO_=[new V3(0,124,-52),new V3(0,130,36),new V3(0,124,46),new V3(0,66,88)];
// Les filaments du ventre etaient pris dans l'os du corps. On les range, anneau par anneau, dans douze os de plus : quatre touffes, trois etages
function filamenter(){
  const m=M.arpenteur,o=m.os,B=[[-70,113],[-56,119],[-36,126],[-14,130],[8,131],[26,130],[38,127.5],[46,125]],V=[[-70,.5],[-56,2.4],[-36,5.6],[-14,8.6],[8,9.2],[26,8],[38,6.4],[46,3]],lin=(T_,z)=>{let i=0;while(i<T_.length-2&&z>T_[i+1][0])i++;const u=lim((z-T_[i][0])/(T_[i+1][0]-T_[i][0]),0,1);return mix(T_[i][1],T_[i+1][1],u)},ventre=z=>lin(B,z)-lin(V,z),n0=o.noms.length,ZF=[-39,-18,2,23];
  for(let n=0;n<3;n++)for(let g=0;g<4;g++){const y=ventre(ZF[g])-[1,14,29][n];o.i[`f${n}${g}`]=o.noms.length;o.noms.push(`f${n}${g}`);o.parent.push(n?n0+(n-1)*4+g:0);o.p.push(new V3(0,y,ZF[g]))}
  for(const l of m.lods){const x=l.a.aX,q=l.a.position,a=x.array,r=q.array;for(let i=0;i<q.count;i++){if(a[i*4+2]!==0)continue;const X=r[i*3],Y=r[i*3+1],Z=r[i*3+2],b=ventre(Z);if(abs(X)>9||Z<-52||Z>36||Y>b-2.5)continue;const g=Z<-28?0:Z<-8?1:Z<12?2:3,d=b-Y;a[i*4+2]=n0+(d<13?0:d<28?1:2)*4+g}x.needsUpdate=true}
}
// ---------- L'echine. Elle nage sous le sable et n'en sort que par bonds. Chaque plaque passe exactement ou la tete est passee, a distance constante :
// c'est le corps qui se deroule, pas une file de wagons. Trace : un point tous les EPAS metres, hauteur comprise
const EPAS=4,EN=420,ESEG=15;
class Echine{
  constructor(){for(const k of ['X','Y','Z','G'])this[k]=new Float32Array(EN);this.S=Array.from({length:ESEG+1},(_,i)=>({k:1.25*(i?mix(1.02,.30,pow((i-1)/(ESEG-1),1.25)):1),x:0,y:0,z:0,cap:0,ta:0,ro:0,g:0,on:0,av:0}));this.o={x:0,y:0,z:0,g:0};this.vif=0;this.at=14}
  vider(){this.vif=0;this.at=hasard(12,20)}
  // Un couloir plat a l'ouest ou au sud : douze essais, on garde le moins bossu
  naitre(){
    let best=1e9,B=null;for(let q=0;q<12;q++){const a=hasard(2.75,4.55),R=hasard(620,860),s=random()<.5?1:-1,c=a+s*PI/2+autour0(.3),g=random()*TAU,x=sin(a)*R-sin(c)*430,z=-cos(a)*R-cos(c)*430;let lo=1e9,hi=-1e9,X=x,Z=z;for(let d=0;d<900;d+=30){const h=c+.32*sin(d/230+g);X+=sin(h)*30;Z+=cos(h)*30;const y=sol(X,Z);lo=min(lo,y);hi=max(hi,y)}if(hi-lo<best){best=hi-lo;B=[x,z,c,g]}}
    let [x,z,c,g]=B;for(let i=0;i<EN;i++){const h=c+.32*sin(i*EPAS/230+g)+.10*sin(i*EPAS/71+g*2);this.X[i]=x;this.Z[i]=z;this.G[i]=sol(x,z);x+=sin(h)*EPAS;z+=cos(h)*EPAS}
    // Trois bonds inegaux ; entre deux, elle file juste sous la surface
    this.B=[];let u=120+hasard(0,60);for(const [L,H_] of [[hasard(170,215),hasard(30,42)],[hasard(230,275),hasard(50,64)],[hasard(140,180),hasard(18,30)]]){this.B.push({a:u,L,H:H_,e:0,s:0});u+=L+hasard(85,140)}this.fin=u+60;
    for(let i=0;i<EN;i++){let y=-1e9;for(const b of this.B){const s=(i*EPAS-b.a)/b.L,p=s<-.5||s>1.5?-1:sin(PI*s)*(1+.10*sin(TAU*s)),h=p<0?-30*tanh(-p*b.H*1.55/30):p*b.H,g0=this.G[lim(round(b.a/EPAS),0,EN-1)],g1=this.G[lim(round((b.a+b.L)/EPAS),0,EN-1)],w=lim(s,0,1);y=max(y,p<0?this.G[i]+h:mix(g0,g1,w)+h)}this.Y[i]=max(y,this.G[i]-30)}
    this.vif=1;this.u=40;this.t=0;this.r=random()*9;for(const s of this.S){s.on=0;s.av=0}G_SON?.a('geant_sable',this.X[60]*.6,60,this.Z[60]*.6,1)}
  en(u,o=this.o){const q=lim(u/EPAS,0,EN-1.001),i=q|0,k=q-i;o.x=mix(this.X[i],this.X[i+1],k);o.y=mix(this.Y[i],this.Y[i+1],k);o.z=mix(this.Z[i],this.Z[i+1],k);o.g=mix(this.G[i],this.G[i+1],k);return o}
  // Longueur vraie du trace a cet endroit : sur une pente raide, elle avance moins vite a plat
  pente(u){const i=lim(u/EPAS|0,1,EN-2),d=(this.Y[i+1]-this.Y[i-1])/(2*EPAS);return sqrt(1+d*d)}
  maj(dt){
    if(!this.vif){if((this.at-=dt)<0)this.naitre();return}this.t+=dt;const T_=this.t;
    // Elle se hisse en ralentissant, retombe en accelerant
    const h=this.en(this.u),i=lim(this.u/EPAS|0,1,EN-2),pe=(this.Y[i+1]-this.Y[i-1])/(2*EPAS);this.v=(this.v||32)+((33-13*pe/sqrt(1+pe*pe)-6*rampe(h.y-h.g,18,60))-(this.v||32))*vers(1.1,dt);this.u+=this.v/sqrt(1+pe*pe)*dt;
    let u=this.u,vu=0;for(let q=0;q<this.S.length;q++){const s=this.S[q],l=s.k*26;if(q){const e=(this.S[q-1].k+s.k)*.5*26*.74;for(let n=0;n<3;n++)u-=e/3/this.pente(u-e/6)}
      const A=this.en(u+l*.36/this.pente(u),EC1),D=this.en(u-l*.36/this.pente(u),EC2),dx=A.x-D.x,dy=A.y-D.y,dz=A.z-D.z,n=hypot(dx,dz)||1,ph=u/38-T_*1.5+this.r,am=1.1+q*.16;
      // Ondulation propre, faible et lente : elle court de la tete vers la queue
      s.cap=atan2(dx,dz)+.055*sin(ph);s.ta=-atan2(dy,n)+.035*cos(ph*1.13);s.ro=.17*sin(ph*.8-.6);const o=this.en(u);s.x=o.x+cos(s.cap)*am*sin(ph);s.z=o.z-sin(s.cap)*am*sin(ph);s.y=o.y-2.6*s.k;s.g=o.g;s.on=u>0&&s.y>s.g-16*s.k?1:0;s.u=u;if(s.on)vu=1;
      // Le sable qu'elle souleve lui ruisselle du dos tant qu'elle monte
      if(s.on&&s.y>s.g+4&&random()<dt*5.5*s.k){const c=cos(s.cap),i=sin(s.cap),w=autour0(9*s.k),d=autour0(10*s.k);G_FX.p(FUMEE,s.x+c*w+i*d,s.y+7*s.k,s.z-i*w+c*d,i*6,hasard(-1,2),c*6,hasard(2.4,4.4),4,hasard(12,20),.56,.45,.31,.30,.5,5.5)}}
    const f=this.S[this.S.length-1].u;if(vu)G_SISMIQUE=max(G_SISMIQUE,.09);
    // Les deux bouches de chaque bond : la terre s'ouvre, crache tant que le corps passe, puis retombe
    for(const b of this.B)for(let e=0;e<2;e++){const w=b.a+(e?b.L:0),q=this.u-w;if(q<-22||f-w>8)continue;const o=this.en(w),i=lim(w/EPAS|0,0,EN-2),hx=(this.X[i+1]-this.X[i])/EPAS,hz=(this.Z[i+1]-this.Z[i])/EPAS,cle=e?'s':'e';
      if(!b[cle]&&q>-6){b[cle]=1;const F_=b.H/45;for(let n=0;n<(e?34:26);n++){const a=random()*TAU,v=hasard(6,19)*F_;G_FX.p(FUMEE,o.x+cos(a)*9,o.g+2,o.z+sin(a)*9,cos(a)*v+hx*(e?14:9),hasard(8,30)*F_,sin(a)*v+hz*(e?14:9),hasard(4,8),7,hasard(26,46)*(.7+.3*F_),.54,.43,.30,.42,.75,3.2)}G_SISMIQUE=max(G_SISMIQUE,.16);G_SON?.a(e?'geant_pas':'geant_sable',o.x*.6,60,o.z*.6,e?.7*F_:.55,e?.8:1.15)}
      if(random()<dt*17){const a=random()*TAU,r=hasard(8,17),s=random()<.5?1:-1;G_FX.p(FUMEE,o.x+hz*r*s,o.g+2,o.z-hx*r*s,hz*s*hasard(3,11)+hx*5,hasard(5,16),-hx*s*hasard(3,11)+hz*5,hasard(3,6),6,hasard(20,36),.54,.43,.30,.34,.7,2.6)}}
    // Entre deux bonds, un bourrelet file sous la surface
    const o=this.en(this.u);if(o.y<o.g-3&&o.y>o.g-32&&random()<dt*9)G_FX.p(FUMEE,o.x+autour0(9),o.g+1.5,o.z+autour0(9),autour0(4),hasard(2,6),autour0(4),hasard(2.5,5),5,hasard(14,24),.52,.42,.30,.26,.8,.6,0,1);
    if(f>this.fin){this.vif=0;this.at=hasard(50,100)}}
  dessiner(L,T_,c){if(!this.vif)return;for(let q=this.S.length-1;q>=0;q--){const s=this.S[q];if(!s.on)continue;QA.setFromEuler(EUL.set(s.ta,s.cap,s.ro,'YXZ'));const l=q?L:T_||L;l[hypot(s.x-c.x,s.z-c.z)<520?0:l.length-1].ajoute(s.x,s.y,s.z,s.k,QA.x,QA.y,QA.z,QA.w)}}
}
const EC1={x:0,y:0,z:0,g:0},EC2={x:0,y:0,z:0,g:0};
// ---------- L'ensemble
class Lointains{
  constructor(scene,ombres){
    Ponte.preparer(scene,ombres);const act=(n,L,o)=>M[n]?.os?L.filter((q,l)=>l<M[n].lods.length).map((p,l)=>new LotActeur(scene,ombres,n,l,p,'tour',o(l))):null,pie=(n,p)=>M[n]?[0,1].filter(l=>l<M[n].lods.length).map(l=>new LotPiece(scene,ombres,n,l,p,{ombre:false})):null;
    this.la=act('arpenteur',[2,2],()=>({casc:2}));this.lp=act('planeur',[3,10,10],l=>l<2?{casc:2}:{ombre:false});this.le=pie('echine',16);this.lt=pie('echine_tete',2);
    if(this.la)this.AR=new Arpenteur();if(this.le)this.EC=new Echine();if(this.lp){this.PL=new Planeur();this.VO=new Volee()}this.t=hasard(0,40);this.vider();
  }
  // Nouvelle mission : chacun retrouve sa place, au loin et calme
  vider(){this.EC?.vider();this.AR?.placer();this.PL?.placer();this.VO?.placer()}
  get humeur(){return this.AR?.humeur||'calme'}
  get pa(){return this.AR?.p}
  offenser(){this.AR?.offenser()}
  ligne(a,d,L){return this.AR?this.AR.ligne(a,d,L):-1}
  maj(dt){this.t+=dt;if(!(dt>0))return;this.AR?.maj(dt);this.PL?.maj(dt);this.VO?.maj(dt);
    this.EC?.maj(dt)}
  dessiner(cam){const c=cam.position,f=cam.getWorldDirection(AV_);
    if(this.la){for(const l of this.la)l.debut();const A=this.AR,d=hypot(A.p.x-c.x,A.p.z-c.z),P=A.poser();QA.setFromAxisAngle(HAUT,A.cap);this.la[d<620?0:this.la.length-1].ajoute(A.p.x,A.h,A.p.z,1,QA,P.ligne,1,0,0,.4,0,.6,0);for(const l of this.la)l.fin()}
    if(this.lp){const L=this.lp;for(const l of L)l.debut();this.PL.dessiner(L,c,f);this.VO.M.dessiner(L,c,f);for(const o of this.VO.S)o.dessiner(L,c,f);for(const l of L)l.fin()}
    if(this.le){for(const l of this.le)l.debut();for(const l of this.lt||[])l.debut();this.EC.dessiner(this.le,this.lt,c);for(const l of this.le)l.fin();for(const l of this.lt||[])l.fin()}}
}
let G_GEANTS=null;

// ===== 77-robots.js
// Les allies : on les achete, on leur donne un poste, ils le tiennent. L'eclaireur est leger et rapide, le marcheur pese vingt tonnes.
// h : taille par rapport au marcheur. deg, degG : degats sur la foule, sur un colosse. mis : missiles par salve
const NROB=14,ALLIES={robot:{mod:'robot',h:1,pv:2600,deg:4.4,degG:16,cad:9,port:100,portG:310,vit:4.2,mis:4,cap:.9,pas:'robot_pas',tir:'robot_tir'},eclaireur:{mod:'eclaireur',h:.47,pv:1000,deg:4,degG:8,cad:10,port:74,portG:170,vit:8,mis:2,cap:2.2,pas:'eclaireur_pas',tir:'eclaireur_tir'}};
const doublureRobot=()=>{const O=[['bassin','',[0,3.5,0]],['torse','bassin',[0,3.9,0]],['tete','torse',[0,5.7,.8]],['bras_g','torse',[1.7,5.1,.1]],['canons','bras_g',[1.9,4.9,1.6]],['bras_d','torse',[-1.7,5.1,.1]]];for(const [h,s] of [['g',1],['d',-1]])O.push(['cuisse_'+h,'bassin',[s*.95,3.4,0]],['tibia_'+h,'cuisse_'+h,[s*1.15,2.1,-.95]],['pied_'+h,'tibia_'+h,[s*1.2,.45,.05]]);
  const B=[['bassin',[0,3.5,0],[1.7,.8,1.3]],['torse',[0,5,-.1],[2.6,2.1,2.3]],['tete',[0,5.9,1],[1,.6,.9],1],['bras_g',[1.9,4.9,.6],[.8,.9,2]],['canons',[1.9,4.9,2.5],[.45,.45,1.9]],['bras_d',[-1.9,4.95,.6],[1.1,1.1,2.4]]];for(const [h,s] of [['g',1],['d',-1]])B.push(['cuisse_'+h,[s*1.05,2.75,-.45],[.6,1.7,.9]],['tibia_'+h,[s*1.18,1.3,-.45],[.45,1.8,.6]],['pied_'+h,[s*1.2,.25,.3],[.9,.5,1.7]]);const P={bouche:[1.9,4.9,3.5],missile:[-1.9,4.95,1.9],echappement:[0,5.6,-1.4],oeil:[0,5.9,1.5]};doublureOs('robot',O,B,P);const k=.47,q=v=>v.map(x=>x*k);doublureOs('eclaireur',O.map(([a,b,c])=>[a,b,q(c)]),B.map(([a,b,c,d])=>[a,q(b),q(c),d]),Object.fromEntries(Object.entries(P).map(([n,v])=>[n,q(v)])))};
class Robot{
  get x(){return this.p.x}get y(){return this.p.y}get z(){return this.p.z}
  constructor(k){this.k=k;this.PP={robot:new Pose('robot'),eclaireur:new Pose('eclaireur')};this.S=ALLIES.robot;this.P=this.PP.robot;this.p=new V3();this.q=new T.Quaternion();this.pv=0;this.a=0;this.pas=[0,0]}
  naitre(x,z,ciel=0,ty='robot',cap=PI){this.S=ALLIES[ty];this.ty=ty;this.P=this.PP[ty];this.ref=null;Object.assign(this,{pil:0,sien:0,mul:1,a_:null,pvM:this.S.pv,vyS:0,sautC:0,vx:0,vz:0,cx:0,cz:0,feu:0,mis_:0,a:1,pv:this.S.pv,x0:x,z0:z,cap,cap0:cap,pan:0,til:0,v:0,ph:random(),c:0,cm:hasard(2,6),t:0,ang:0,rec:0,cib:-1,g:0,re:random()*.3,mo:0,tomb:0,ciel:ciel?150:0,cr:0,recul:0,n:0,to:0,chu:0,vc:0,sp:0,tb:0,nb:0,dir:1});this.pas[0]=this.pas[1]=0;this.p.set(x,sol(x,z)+this.ciel,z)}
  blesser(d){if(this.pv<=0||this.ciel>0)return;this.pv-=d;const p=this.p;for(let i=0;i<3;i++)G_FX.p(ETINCELLE,p.x+autour0(1.3),p.y+hasard(1,5)*this.S.h,p.z+autour0(1.3),autour0(7),hasard(1,8),autour0(7),.5,.06,.01,3,2,.8,1,1,14,.03);if(random()<.35)G_SON?.a('impact_metal',p.x,p.y+3,p.z,1.1,.7);if(this.pv<=0)this.mourir()}
  mourir(){this.mo=.001;const p=this.p;G_SON?.a('robot_meurt',p.x,p.y+3,p.z,2);G_HUD?.dire(this.ty==='robot'?'Marcheur perdu':'Éclaireur perdu',1.8);if(G_P?.etat==='jeu'&&random()<.6)G_HUD?.radio('allie_tombe');G_ARMES.explosion(p.x,p.y+3.4*this.S.h,p.z,4.6*mix(.6,1,this.S.h),140*this.S.h,{sansFort:1,tour:1})}
  maj(dt,L){
    const p=this.p;if(this.ciel>0){this.vc=(this.vc||8)+34*dt;this.ciel-=this.vc*dt;if(this.ciel<26)this.vc=max(16,this.vc-190*dt);p.y=sol(p.x,p.z)+max(0,this.ciel);if(!this.cr&&this.ciel<32){this.cr=1;G_SON?.a('largage',p.x,p.y,p.z,2.2)}for(let i=0;i<3;i++)G_FX.p(FEU,p.x+autour0(1.2),p.y-.4,p.z+autour0(1.2),autour0(3),-22,autour0(3),.4,.8,2.4,2.4,1.2,.4,.9);if(this.ciel<=0){this.ciel=0;this.vc=0;G_FX.poussiere(p.x,p.y,p.z,9,30,2);G_TERRAIN.creuser(p.x,p.z,3,.6);if(this.sien)G_ARMES.auteur=this.a_;G_ESSAIM.zone(p.x,p.y+1,p.z,8,300*G_ESSAIM.force,{pousse:26,haut:9,par:this.sien?'poste':'tour'});if(this.sien)G_ARMES.auteur=null;G_FX.sec=max(G_FX.sec,9/(9+hypot(p.x-G_J.p.x,p.z-G_J.p.z)))}this.poser(dt);return}
    if(this.mo){this.mo+=dt;this.chu=min(1,(this.chu||0)+dt*(.4+(this.chu||0)*3));if(this.chu>=1&&!this.tomb){this.tomb=1;G_FX.poussiere(p.x,p.y,p.z,6,16);G_SON?.a('chute_corps',p.x,p.y,p.z,2,.7)}if(random()<dt*5)G_FX.p(FUMEE,p.x+autour0(1),p.y+2,p.z+autour0(1),autour0(.4),hasard(1.4,3),autour0(.4),hasard(3,6),.6,3.4,.06,.055,.05,.5,.5,-.5);this.poser(dt);return}
    this.chu=0;if(this.pil){this.t+=dt;this.conduire(dt);this.poser(dt);return}
    this.t+=dt;this.re-=dt;let nb=0,rx=0,rz=0;if(this.re<=0){this.re=.35;G_ESSAIM.autour(p.x,p.z,12,(i,r2)=>{nb++;const d=sqrt(r2)||1;rx-=(fX[i]-p.x)/d;rz-=(fZ[i]-p.z)/d});this.nb=nb;this.cib=this.choisir()}
    // Deborde, il recule vers la butte en tirant ; soulage, il reprend sa place
    const db=hypot(p.x,p.z);this.recul=lim(this.recul+(this.nb>7?1:-.35)*dt*.5,0,1);const lb=hypot(this.x0,this.z0-4)||1,rk=this.recul*min(10,lb*.5)/lb,X=this.x0*(1-rk)-p.x,Z=this.z0-(this.z0-4)*rk-p.z,d=hypot(X,Z);let ve=d>1.4?min(this.S.vit*(this.recul>.3?1.3:1),d*.9):0;for(const r of L)if(r!==this&&r.a&&!r.mo){const a=p.x-r.p.x,b=p.z-r.p.z,l=hypot(a,b);if(l<3.4*(this.S.h+r.S.h)&&l>.1){p.x+=a/l*dt*2;p.z+=b/l*dt*2}}
    this.v+=(ve-this.v)*vers(2.4,dt);const di=d>.1?[X/d,Z/d]:[0,0];p.x+=di[0]*this.v*dt;p.z+=di[1]*this.v*dt;const y=G_FORT.contact(T7.set(p.x,p.y,p.z),1.6*mix(.5,1,this.S.h),5*this.S.h,1.2);p.x=T7.x;p.z=T7.z;p.y+=((y-p.y>2?sol(p.x,p.z):y)-p.y)*vers(7,dt);
    const face=this.cib>=0||this.cib<=-10?this.vers_():this.cap0;this.cap=angle(this.cap+lim(angle(face-this.cap),-this.S.cap*dt,this.S.cap*dt));this.dir=ve>.6?cos(atan2(X,Z)-this.cap)<-.2?-1:1:1;this.ph+=this.dir*this.v*dt/(4.6*this.S.h);for(let i=0;i<2;i++){const u=((this.ph+i*.5)%1+1)%1,b=u<.6?1:0;if(b&&!this.pas[i]&&this.v>.6){const dj=hypot(p.x-G_J.p.x,p.z-G_J.p.z);G_SON?.a(SONS[this.S.pas]?this.S.pas:'robot_pas',p.x,p.y,p.z,mix(.5,1.1,this.S.h));G_FX.poussiere(p.x,p.y,p.z,2*this.S.h,4*this.S.h);if(dj<14)G_FX.sec=max(G_FX.sec,.22*this.S.h*(1-dj/14));if(this.S.h>.8)G_ESSAIM.zone(p.x,p.y,p.z,1.8,160*G_ESSAIM.force,{brule:false,sansSouffle:1,par:'tour'})}this.pas[i]=b}
    this.tirer(dt);this.poser(dt);
  }
  vers_(){const c=this.cible(T6);return atan2(c.x-this.p.x,c.z-this.p.z)}
  cible(o){return G_ESSAIM.centre(this.cib,o)}
  choisir(){if(!enBataille())return -1;const p=this.p,B=[];for(let q=2;q<GEANTS.length;q++){const g=GEANTS[q];if(g.vif&&(q!==0||g.et==='ouvert')){const d=g.centre(T1).distanceTo(p);if(d<(this.nb>4?0:g.rage?this.S.portG:this.S.portG*.68))return -10-q}}let m=-1,b=1e9;for(const R of [26,60,this.S.port]){G_ESSAIM.autour(p.x,p.z,R,(i,r2)=>{if(fPor[i])return;const s=sqrt(r2)*(fEsp[i]===1?.8:1)+abs(angle(atan2(fX[i]-p.x,fZ[i]-p.z)-this.cap-this.pan))*7+random()*6;if(s<b){b=s;m=i}});if(m>=0)break}if(m>=0){this.g=fGen[m];return m}return -1}
  tirer(dt){
    this.rec=max(0,this.rec-dt*9);this.tb=max(0,(this.tb||0)-dt);const E=G_ESSAIM,ok=E.vivante(this.cib,this.cib>=0?this.g:undefined);if(!ok){this.cib=-1;this.pan+=(sin(this.t*.6+this.k)*.5-this.pan)*vers(1,dt);this.til+=(0-this.til)*vers(2,dt);this.sp=max(0,(this.sp||0)-dt);return}
    const p=this.p,c=this.cible(T3),dx=c.x-p.x,dz=c.z-p.z,l=hypot(dx,dz),a=angle(atan2(dx,dz)-this.cap);this.pan=lim(angle(this.pan+lim(angle(a-this.pan),-2.6*dt,2.6*dt)),-1.7,1.7);this.til+=(atan2(c.y-p.y-4.9*this.S.h,l)-this.til)*vers(6,dt);this.ang+=(this.sp||0)*dt*30;const e=abs(angle(a-this.pan));this.sp=min(1,(this.sp||0)+dt*1.6);this.c-=dt;
    if(e<.12&&this.sp>.7&&this.c<=0){this.c=max(this.c,-dt)+1/this.S.cad;const b=this.pt('canons','bouche',T4),D=T5.copy(c).sub(b).normalize();D.x+=autour0(.016);D.y+=autour0(.012);D.z+=autour0(.016);D.normalize();const k=G_ARMES.balle(b.clone(),D.clone(),{deg:(this.cib<=-10?this.S.degG:this.S.deg*G_P.fd)*this.mul,port:this.cib<=-10?this.S.portG:this.S.port+50,perce:1,pousse:9,par:'tour'},'balle',b.clone(),[2.8,1.5,.4],random()<.6)[0];this.n+=k;this.rec=1;G_FX.p(ECLAT,b.x,b.y,b.z,0,0,0,.05,.4,1,2.8,1.35,.38,.9);if(random()<.4)G_FX.lumiere(b.x,b.y,b.z,70,1,.7,.35,18,26);this.tb=.14;if(random()<.4)G_ARMES.douilles.ajoute(p.x+autour0(.5),p.y+4.6*this.S.h,p.z+autour0(.5),autour0(3),1.5,autour0(3),1.8)}
    // Quatre missiles, sur un colosse ou dans la masse
    this.cm-=dt;if(this.cm<=0&&l>26&&e<.4&&enBataille()){const gros=this.cib<=-10;let tx=c.x,tz=c.z,n=0;if(!gros){E.autour(c.x,c.z,7,()=>n++);if(n<6&&l<80){this.cm=.8;return}}this.cm=hasard(8,11);for(let i=0;i<this.S.mis;i++)apres(i*.13+.01,()=>{if(this.pv<=0)return;const b=this.pt('bras_d','missile',T4).clone(),q=gros&&E.vivante(this.cib)?this.cible(T3).clone():new V3(tx+autour0(7),0,tz+autour0(7));if(!gros)q.y=praticable(q.x,q.z);q.x+=autour0(1.6);q.z+=autour0(1.6);const v=q.sub(b).normalize().multiplyScalar(105);v.y+=5;G_ARMES.pr.push({ty:'missile',p:b,v,t:0,R:3.8,D:gros?150:55*G_P.fd});G_SON?.a('robot_missile',b.x,b.y,b.z,1.2);for(let j=0;j<5;j++)G_FX.p(FUMEE,b.x,b.y,b.z,autour0(3),hasard(0,2),autour0(3),1,.4,2.2,.5,.48,.45,.5,1.6)})}
  }
  monde(v,o){return o.copy(v).applyQuaternion(this.q).add(this.p)}
  pt(os,n,o){return this.monde(this.P.point(os,M[this.S.mod].points[n],o),o)}
  poser(dt){
    const P=this.P.repos(),o=P.o,H=this.S.h,am=min(1,this.v/(2.4*mix(.7,1,H))),ph=this.ph*TAU,TP=U.temps.value+this.k,m=doux(this.chu||0);this.q.setFromAxisAngle(HAUT,this.cap);P.d[0].set(sin(ph)*.10*am*H,(-.10*am-abs(sin(ph))*.12*am-m*1.5-(this.ciel>0?-.2:0))*H,0);P.tourne('bassin',.03*am,0,sin(ph)*.05*am+m*.5);P.tourne('torse',.02*sin(TP)+m*.5-this.rec*.012,this.pan,-sin(ph)*.03*am);P.tourne('tete',-this.til*.5,.15*sin(TP*.5),0);P.tourne('bras_g',-this.til+this.rec*.03+m*.7,0,0);P.tourne('bras_d',-this.til*.8-.05+m*.5,0,0);P.tourne('canons',0,0,this.ang);P.calcul();
    for(const [n,k,c] of [['g',1,0],['d',-1,.5]]){const R=o.p[o.i['pied_'+n]];let u=((this.ph+c)%1+1)%1,z,h=0,le=0;const A=4.6*.3*H;if(u<.6)z=mix(A,-A,u/.6);else{const w=(u-.6)/.4;z=mix(-A,A,w*w*(3-2*w));h=sin(PI*w)*.75*H;le=sin(PI*w)}z*=am;h*=am;le*=am;const x=R.x,Z=R.z+z+k*.25*(1-am)*H,c1=cos(this.cap),s1=sin(this.cap),dy=this.ciel>0?.2:lim(sol(this.p.x+x*c1+Z*s1,this.p.z-x*s1+Z*c1)-this.p.y,-.7,.7);P.ik('cuisse_'+n,'tibia_'+n,R,CV[0].set(x,R.y+h+dy*(1-m),Z),CV[1].set(k*.05,.1,-1));P.suit('pied_'+n,QA.setFromEuler(EUL.set(le*.4,0,0,'YXZ')))}
    if(m){QCO.setFromAxisAngle(CV[5].set(sin(this.cap),0,cos(this.cap)),m*1.25*(this.k%2?1:-1));this.q.premultiply(QCO)}
  }
}
class Robots{
  constructor(scene,ombres){doublureRobot();this.lo={};for(const n of ['robot','eclaireur']){const m=M[n];this.lo[n]=[0,1,2,3].filter(l=>l<m.lods.length).map(l=>new LotActeur(scene,ombres,n,l,NROB,'tour'))}this.L=Array.from({length:NROB},(_,i)=>new Robot(i))}
  vider(){for(const r of this.L){r.a=0;r.mo=0;r.pv=0;r.ciel=0;r.ref=null}}
  // Un allie prend son poste. ciel : il est largue
  poster(ty,x,z,cap=PI,ciel=0){const r=this.L.find(r=>!r.a)||this.L.filter(r=>r.mo).sort((a,b)=>b.mo-a.mo)[0];if(!r)return null;r.naitre(x,z,ciel,ty,cap);return r}
  compte(ty){let n=0;for(const r of this.L)if(r.a&&r.pv>0&&(!ty||r.ty===ty))n++;return n}
  get vivants(){let n=0;for(const r of this.L)if(r.a&&r.pv>0)n++;return n}
  maj(dt){const T={};for(const r of this.L)if(r.a){r.maj(dt,this.L);if(r.tb>0){const d=hypot(r.p.x-G_J.p.x,r.p.z-G_J.p.z);T[r.ty]=(T[r.ty]||0)+1/(1+d*.03)}}for(const k in T)G_SON?.boucle(SONS[ALLIES[k].tir]?ALLIES[k].tir:'robot_tir',min(1.2,.5*sqrt(T[k]))*(k==='robot'?1:.7),k==='robot'||SONS[ALLIES[k].tir]?1:1.4)}
  dessiner(cam){const c=cam.position;for(const k in this.lo)for(const l of this.lo[k])l.debut();for(const r of this.L){if(!r.a)continue;r.P.ecrire();const d=hypot(r.p.x-c.x,r.p.y-c.y,r.p.z-c.z)/mix(.6,1,r.S.h),l=this.lo[r.ty];l[min(l.length-1,d<40?0:d<110?1:d<260?2:3)].ajoute(r.p.x,r.p.y,r.p.z,1,r.q,r.P.ligne,max(0,r.pv/r.pvM),(r.sp||0)*.5*(r.tb>0?1:.4),r.rec*.12)}for(const k in this.lo)for(const l of this.lo[k])l.fin()}
}
let G_ROBOTS=null;

// ===== 78-baudets.js
// Les Baudets : les robots de bat de la caravane. Ils forent, portent le minerai, reparent ce qui casse, et se cachent quand ca approche.
// Chaque bac livre est a nous : c'est eux qui paient la base.
const NBAU=8,NAV_N=136,NAV_0=-68,REFUGES=[[-8.6,4.4],[8.9,6.4],[-3.6,12.6],[6.2,11.6],[-9.2,-3.4],[9.8,-1.6],[2.6,3.6],[-2.8,3.4]];
const doublureBaudet=()=>{if(M.baudet)return;const O=[['bassin','',[0,.62,0]],['torse','bassin',[0,.76,0]],['tete','torse',[0,1.28,.10]],['bras1_g','torse',[.30,1.12,.02]],['bras2_g','bras1_g',[.36,.86,-.02]],['bras1_d','torse',[-.30,1.12,.02]],['bras2_d','bras1_d',[-.36,.86,-.02]],['cuisse_g','bassin',[.14,.60,0]],['tibia_g','cuisse_g',[.15,.34,.07]],['pied_g','tibia_g',[.15,.08,0]],['cuisse_d','bassin',[-.14,.60,0]],['tibia_d','cuisse_d',[-.15,.34,.07]],['pied_d','tibia_d',[-.15,.08,0]]],
  B=[['bassin',[0,.62,0],[.34,.18,.26]],['torse',[0,1,-.02],[.52,.50,.36]],['tete',[0,1.36,.14],[.30,.26,.24],1]];for(const [h,s] of [['g',1],['d',-1]])B.push(['bras1_'+h,[s*.34,.99,0],[.10,.28,.10]],['bras2_'+h,[s*.38,.72,.02],[.09,.30,.09]],['cuisse_'+h,[s*.145,.47,.03],[.12,.28,.12]],['tibia_'+h,[s*.15,.21,.03],[.10,.28,.10]],['pied_'+h,[s*.15,.05,.06],[.18,.10,.32]]);
  doublureOs('baudet',O,B,{pince_g:[.39,.54,.04],pince_d:[-.39,.54,.04],dos:[0,1.22,-.30],oeil:[0,1.36,.27],torche:[-.39,.52,.14]})};
// ---------- Trajets : une grille d'un metre autour du puits, relue quand le relief change
class Nav{
  constructor(){const n=NAV_N*NAV_N;this.b=new Uint8Array(n);this.g=new Float32Array(n);this.de=new Int32Array(n);this.vu=new Int32Array(n);this.tas=new Int32Array(n*2);this.cle=new Float32Array(n*2);this.k=0;this.sale=true}
  c(x,z){return lim(floor(x-NAV_0),0,NAV_N-1)+NAV_N*lim(floor(z-NAV_0),0,NAV_N-1)}
  lire(){this.sale=false;const B=this.b;for(let j=0;j<NAV_N;j++)for(let i=0;i<NAV_N;i++){let m=0;for(const [a,b] of [[.25,.25],[.75,.25],[.25,.75],[.75,.75]]){const k=icm(NAV_0+i+a,NAV_0+j+b);if(HS[k]-HC[k]-H[k]>.5||HC[k]>1.4)m++}B[i+j*NAV_N]=m?1:0}
    // Une marge d'une case autour des obstacles, sans fermer les passages deja etroits
    const A=B.slice();for(let j=1;j<NAV_N-1;j++)for(let i=1;i<NAV_N-1;i++){const k=i+j*NAV_N;if(!A[k]&&(A[k-1]||A[k+1]||A[k-NAV_N]||A[k+NAV_N]))B[k]=2}}
  libre(c){if(this.b[c]!==1)return c;const i=c%NAV_N,j=c/NAV_N|0;for(let r=1;r<7;r++)for(let b=-r;b<=r;b++)for(let a=-r;a<=r;a++){if(max(abs(a),abs(b))!==r)continue;const x=i+a,y=j+b;if(x<0||y<0||x>=NAV_N||y>=NAV_N)continue;const k=x+y*NAV_N;if(this.b[k]!==1)return k}return c}
  droit(x0,z0,x1,z1){const d=hypot(x1-x0,z1-z0),n=ceil(d*2);for(let q=1;q<=n;q++)if(this.b[this.c(x0+(x1-x0)*q/n,z0+(z1-z0)*q/n)]===1)return false;return true}
  chemin(x0,z0,x1,z1){
    if(this.sale)this.lire();if(this.droit(x0,z0,x1,z1))return [[x1,z1]];
    const N=NAV_N,a=this.libre(this.c(x0,z0)),b=this.libre(this.c(x1,z1)),bx=b%N,bz=b/N|0,q=++this.k,{g,de,vu,tas,cle}=this,h=c=>{const u=abs(c%N-bx),v=abs((c/N|0)-bz);return max(u,v)+.414*min(u,v)};let t=0,n=0;
    const pousse=(i,k)=>{let p=t++;while(p>0){const r=p-1>>1;if(cle[r]<=k)break;tas[p]=tas[r];cle[p]=cle[r];p=r}tas[p]=i;cle[p]=k},tire=()=>{const r=tas[0],i=tas[--t],k=cle[t];let p=0;for(;;){let s=p*2+1;if(s>=t)break;if(s+1<t&&cle[s+1]<cle[s])s++;if(cle[s]>=k)break;tas[p]=tas[s];cle[p]=cle[s];p=s}tas[p]=i;cle[p]=k;return r};
    g[a]=0;vu[a]=q;de[a]=-1;pousse(a,h(a));let ok=false;while(t&&n++<7000){const c=tire();if(c===b){ok=true;break}const i=c%N,j=c/N|0;for(let w=0;w<8;w++){const x=i+VOIS[w][0],y=j+VOIS[w][1];if(x<0||y<0||x>=N||y>=N)continue;const o=x+y*N;if(this.b[o]===1)continue;if(w&1&&(this.b[i+y*N]===1||this.b[x+j*N]===1))continue;const e=g[c]+(w&1?1.414:1)*(this.b[o]===2?1.9:1);if(vu[o]!==q||e<g[o]-1e-4){vu[o]=q;g[o]=e;de[o]=c;pousse(o,e+h(o))}}}
    if(!ok)return [[x1,z1]];const L=[];for(let c=b;c>=0;c=de[c])L.push([NAV_0+c%N+.5,NAV_0+(c/N|0)+.5]);L.reverse();const R=[];let i=0;while(i<L.length-1){let j=min(L.length-1,i+24);while(j>i+1&&!this.droit(L[i][0],L[i][1],L[j][0],L[j][1]))j--;R.push(L[j]);i=j}if(this.b[this.c(x1,z1)]!==1)R.push([x1,z1]);return R}
}
const G_NAV=new Nav();
class Baudet{
  get x(){return this.p.x}get y(){return this.p.y}get z(){return this.p.z}
  constructor(k){this.k=k;this.P=new Pose('baudet');this.p=new V3();this.q=new T.Quaternion();this.a=0;this.pv=0;this.S={pv:170};this.mA=new V3();this.mq=new T.Quaternion();this.pas=[0,0]}
  naitre(x,z,cap,role){Object.assign(this,{a:1,pv:170,cap,v:0,ph:random(),role,et:'repos',t:hasard(0,1.2),L:null,bac:0,peur:0,mo:0,re:random()*.3,cib:null,an:random()*9,bas:0,oe:1,bip:hasard(3,14),so:0,sou:0,reg:0,regA:0,poste:this.k});this.p.set(x,sol(x,z),z);this.q.setFromAxisAngle(HAUT,cap)}
  aller(x,z,v,f){this.L=G_NAV.chemin(this.p.x,this.p.z,x,z);this.vm=v;this.fin=f;this.et='marche'}
  blesser(d){if(this.pv<=0||G_P.gagne||G_P.phase!=='vague')return;this.pv-=d;const p=this.p;for(let i=0;i<3;i++)G_FX.p(ETINCELLE,p.x+autour0(.3),p.y+hasard(.4,1.4),p.z+autour0(.3),autour0(5),hasard(1,6),autour0(5),.4,.035,.01,3,2,.8,1,1,14,.03);if(random()<.4)G_SON?.a('impact_metal',p.x,p.y+1,p.z,.7,1.3);if(this.pv<=0)this.tomber()}
  tomber(){this.pv=0;this.fuit=this.peur=0;this.fin=null;this.cib=null;this.et='terre';this.mo=.001;this.t=0;this.L=null;const p=this.p;if(this.bac)this.bac=0;G_SON?.a(SONS.baudet_tombe?'baudet_tombe':'robot_meurt',p.x,p.y+1,p.z,1.1,SONS.baudet_tombe?1:1.7);G_FX.poussiere(p.x,p.y,p.z,1.6,6);G_BAUDETS.perdus++;G_HUD?.baudet?.(this);G_HUD?.alerte('baudet_tombe',35)}
  relever(){this.pv=110;this.mo=0;this.et='repos';this.t=.8;G_SON?.a(SONS.baudet_bip?'baudet_bip':'ui_survol',this.p.x,this.p.y+1,this.p.z,.9);G_HUD?.baudet?.(this)}
  // ---------- Que faire maintenant
  decider(B){
    const p=this.p;
    if(this.role==='foreur'){const [x,z,a]=POSTES.foreur[this.k%3];if(hypot(x-p.x,z-p.z)>.7)this.aller(x,z,2.2,()=>{this.et='fore';this.capV=a;this.t=hasard(4,9)});else{this.et='fore';this.capV=a;this.t=hasard(5,11)}return}
    const r=B.aReparer(this);if(r){const c=this.cib=r;const d=hypot(p.x-c.x,p.z-c.z)||1,R=c.R??1.6,tx=c.x+(p.x-c.x)/d*R,tz=c.z+(p.z-c.z)/d*R;this.aller(tx,tz,2.6,()=>{this.et='soude';this.capV=atan2(c.x-this.p.x,c.z-this.p.z);this.t=0});return}
    if(!this.bac){const [x,z]=POSTES.charge[this.k%3],a=this.k*.9;this.aller(x+cos(a)*.5,z+sin(a)*.5,2.35,()=>{this.et='charge';this.capV=atan2(-this.p.x,-this.p.z);this.t=1.5})}
    else{const [x,z]=POSTES.depot[this.k%3],a=this.k*1.3;this.aller(x+cos(a)*.6,z+sin(a)*.6,1.75,()=>{this.et='depose';this.t=1.0;this.capV=atan2(x-this.p.x,z-this.p.z)||this.cap})}}
  fuir(m){let b=-1e9,R=null;const p=this.p,mx=m?fX[m-1]:0,mz=m?fZ[m-1]:0;for(const [x,z] of REFUGES){const s=hypot(x-mx,z-mz)*1.2-hypot(x-p.x,z-p.z)*.8+random()*3;if(s>b&&G_NAV.b[G_NAV.c(x,z)]!==1){b=s;R=[x,z]}}if(!R)R=[p.x-(mx-p.x)*.3,p.z-(mz-p.z)*.3];this.cib=null;if(!this.peur)G_SON?.a(SONS.baudet_peur?'baudet_peur':'ui_refus',p.x,p.y+1,p.z,1.1);this.peur=3;this.aller(R[0]+autour0(.7),R[1]+autour0(.7),4.7,()=>{this.et='cache';this.t=3});this.fuit=1}
  maj(dt,B){
    const p=this.p,jeu=G_P.phase==='vague'&&G_P.etat==='jeu'&&!G_P.gagne;this.an+=dt;this.re-=dt;this.bip-=dt;this.so=max(0,this.so-dt*6);if(this.bip<0){this.bip=hasard(9,26);if(this.pv>0&&random()<.7)G_SON?.a(SONS.baudet_bip?'baudet_bip':'ui_survol',p.x,p.y+1.2,p.z,.5,hasard(.9,1.15))}
    if(this.et==='terre'){this.t+=dt;this.mo=min(1,this.mo+dt*2.4);if(random()<dt*3)G_FX.p(FUMEE,p.x+autour0(.2),p.y+.5,p.z+autour0(.2),autour0(.3),hasard(.8,1.6),autour0(.3),hasard(1.5,3),.15,1.1,.08,.075,.07,.45,.6,-.4);if(random()<dt*1.6)G_FX.p(ETINCELLE,p.x,p.y+.6,p.z,autour0(3),hasard(1,4),autour0(3),.4,.03,.01,3,2,.8,1,1,14,.03);if(this.t>40||!jeu&&this.t>4)this.relever();this.poser(dt);return}
    if(this.re<0){this.re=.28;const m=jeu?G_ESSAIM.plusProche(p.x,p.y,p.z,this.role==='foreur'?7.5:10.5,i=>!fPor[i]):-1;if(m>=0){this.peur=3;if(!this.fuit)this.fuir(m+1);else if(this.et==='cache'&&hypot(fX[m]-p.x,fZ[m]-p.z)<4.5&&random()<.3)this.fuir(m+1)}}
    this.peur=max(0,this.peur-dt);if(this.fuit&&!this.peur&&this.et==='cache'){this.fuit=0;this.et='repos';this.t=hasard(.2,.9)}
    let vv=0;if(this.et==='marche'){const c=this.L?.[0];if(!c){this.et='repos';this.L=null;const f=this.fin;this.fin=null;f?.()}else{const dx=c[0]-p.x,dz=c[1]-p.z,d=hypot(dx,dz);if(d<(this.L.length>1?.55:.22)){this.L.shift()}else{vv=min(this.vm,d*3+.6);const cv=atan2(dx,dz);this.cap=angle(this.cap+lim(angle(cv-this.cap),-6*dt,6*dt));const k=max(0,cos(angle(cv-this.cap)));vv*=k;p.x+=sin(this.cap)*vv*dt;p.z+=cos(this.cap)*vv*dt;
        // Ils s'evitent, et s'ecartent du joueur
        for(const o of B.L){if(o===this||!o.a)continue;const a=p.x-o.p.x,b=p.z-o.p.z,l=hypot(a,b);if(l<.85&&l>.01){p.x+=a/l*dt*1.4;p.z+=b/l*dt*1.4}}const a=p.x-G_J.p.x,b=p.z-G_J.p.z,l=hypot(a,b);if(l<1.1&&l>.01&&abs(p.y-G_J.p.y)<2){p.x+=a/l*dt*3;p.z+=b/l*dt*3}
        this.bl=(this.bl||0)+(hypot(p.x-(this.ox??p.x),p.z-(this.oz??p.z))<vv*dt*.35?dt:-dt);this.bl=max(0,this.bl);if(this.bl>1.6){this.bl=0;G_NAV.sale=true;const e=this.L[this.L.length-1];this.L=G_NAV.chemin(p.x,p.z,e[0],e[1])}this.ox=p.x;this.oz=p.z}}}
    else if(this.et==='repos'){this.t-=dt;if(this.t<0&&(jeu||G_P.etat==='titre'||G_P.phase==='choix'))this.decider(B)}
    else if(this.et==='cache'){this.t-=dt}
    else if(this.et==='fore'){this.tourner(dt);this.t-=dt;if(random()<dt*1.1)this.so=1;if(this.t<0){this.t=hasard(5,11);this.reg=hasard(-1,1)}}
    else if(this.et==='charge'){this.tourner(dt);this.t-=dt;if(this.t<0){this.bac=1;G_SON?.a(SONS.bac_pose?'bac_pose':'impact_metal',p.x,p.y+.6,p.z,.5,.8);this.et='repos';this.t=.1}}
    else if(this.et==='depose'){this.tourner(dt);this.t-=dt;if(this.t<.35&&this.bac){this.bac=0;G_SON?.a(SONS.bac_pose?'bac_pose':'impact_metal',p.x,p.y+.4,p.z,.8,.7);G_FX.poussiere(p.x+sin(this.cap)*.6,p.y,p.z+cos(this.cap)*.6,.8,3);G_P.livrer?.(p.x,p.y+1,p.z)}if(this.t<0){this.et='repos';this.t=.15}}
    else if(this.et==='soude'){this.tourner(dt);this.t+=dt;this.sou=1;const c=this.cib;if(random()<dt*26){const b=this.monde(this.P.point('bras2_d',M.baudet.points.torche,T4),T5);G_FX.p(ETINCELLE,b.x,b.y,b.z,autour0(3)+sin(this.cap)*2,hasard(0,4),autour0(3)+cos(this.cap)*2,.5,.025,.008,2.6,2.8,3.4,1,1,13,.03);if(random()<.25)G_FX.p(HALO,b.x,b.y,b.z,0,0,0,.06,.9,.6,1.2,1.8,3,1)}if(random()<dt*7){const b=this.p;G_FX.lumiere(b.x+sin(this.cap)*.6,b.y+1.1,b.z+cos(this.cap)*.6,26,.6,.8,1,9,16)}G_SON?.boucle(SONS.soudure?'soudure':'feu',.5/(1+hypot(p.x-G_J.p.x,p.z-G_J.p.z)*.12),SONS.soudure?1:1.6);
      if(c.bau){if(c.bau.pv>0||this.t>4.2){if(c.bau.pv<=0)c.bau.relever();this.cib=null;this.et='repos';this.t=.2}}else if(this.t>B.rep){this.t=0;const e=c.e;if(!e.vif&&!e.nPort||e.vif>=e.n||!G_FORT.reparer(e)){this.cib=null;this.et='repos';this.t=.2}else G_SON?.a('construire',e.x,e.y+1,e.z,.45,1.3)}}
    if(this.et!=='soude')this.sou=max(0,this.sou-dt*3);this.v+=(vv-this.v)*vers(9,dt);this.ph+=this.v*dt/(1.05);const y=sol(p.x,p.z)+(dedans(p.x,p.z)?lireG(HC,p.x,p.z)*.85:0);p.y+=(y-p.y)*vers(12,dt);
    for(let i=0;i<2;i++){const u=((this.ph+i*.5)%1+1)%1,b=u<.6?1:0;if(b&&!this.pas[i]&&this.v>.5){const d=hypot(p.x-G_J.p.x,p.z-G_J.p.z);if(d<26)G_SON?.a(SONS.baudet_pas?'baudet_pas':'eclaireur_pas',p.x,p.y,p.z,.35,SONS.baudet_pas?1:1.5);G_FX.p(FUMEE,p.x,p.y+.05,p.z,autour0(.3),.4,autour0(.3),.7,.08,.45,.46,.37,.27,.28,2)}this.pas[i]=b}
    this.poser(dt)}
  tourner(dt){this.cap=angle(this.cap+lim(angle((this.capV??this.cap)-this.cap),-5*dt,5*dt))}
  monde(v,o){return o.copy(v).applyQuaternion(this.q).add(this.p)}
  // ---------- Le corps
  poser(dt){
    const P=this.P.repos(),o=P.o,am=min(1,this.v/1.4),ph=this.ph*TAU,t=this.an,mo=doux(this.mo),pe=this.pe=(this.pe||0)+((this.et==='cache'?1:0)-(this.pe||0))*vers(6,dt),fu=this.fuit&&this.et==='marche'?1:0,ba=this.kb=(this.kb||0)+((this.bac||this.et==='charge'&&this.t<.7?1:0)-(this.kb||0))*vers(9,dt),fo=this.et==='fore'?1:0,sd=this.sou,ch=this.et==='charge'?sin(PI*lim(this.t/1.5,0,1)):this.et==='depose'?sin(PI*lim(this.t/1.0,0,1)):0;this.kf=(this.kf||0)+(fo-(this.kf||0))*vers(5,dt);const kf=this.kf,lv=sin(t*3.1);
    // L'oeil cherche : il regarde sa tache, le joueur, ou ce qui lui fait peur
    if((this.regA-=dt)<0){this.regA=hasard(.8,3);this.reg=hasard(-.9,.9)*(1-ba*.5);if(this.k%2&&hypot(this.p.x-G_J.p.x,this.p.z-G_J.p.z)<9)this.reg=lim(angle(atan2(G_J.p.x-this.p.x,G_J.p.z-this.p.z)-this.cap),-1.1,1.1)}this.tt=(this.tt||0)+(this.reg-(this.tt||0))*vers(7,dt);
    const des=-.26*pe-.20*ch-.42*mo-.02*am;P.d[0].set(sin(ph)*.03*am,des-abs(sin(ph))*.035*am+.012*lv*kf,0);P.tourne('bassin',.06*am+.18*fu+.30*pe+.30*ch,sin(ph)*.05*am,sin(ph)*.06*am);P.tourne('torse',.05*sin(t*1.3)*.4+.26*pe+.38*ch-.12*ba+.10*kf+.06*lv*kf+.10*sd+(pe?.02*sin(t*41):0),-sin(ph)*.05*am,0);P.tourne('tete',.10*sin(t*.7)-.10*kf-.30*ch+.38*pe-.22*sd+.5*mo,this.tt*(1-pe),.10*sin(t*.9+this.k));P.calcul();
    this.q.setFromAxisAngle(HAUT,this.cap);if(mo){QCO.setFromAxisAngle(CV[5].set(sin(this.cap),0,cos(this.cap)),mo*1.42*(this.k%2?1:-1));this.q.premultiply(QCO)}
    for(const [h,k,c] of [['g',1,0],['d',-1,.5]]){const R=o.p[o.i['pied_'+h]];let u=((this.ph+c)%1+1)%1,z,y=0,le=0;const A=.30+.10*fu;if(u<.6)z=mix(A,-A,u/.6);else{const w=(u-.6)/.4;z=mix(-A,A,w*w*(3-2*w));y=sin(PI*w)*(.13+.08*fu);le=sin(PI*w)}z*=am;y*=am;P.ik('cuisse_'+h,'tibia_'+h,R,CV[0].set(R.x+k*.03*(1-am)+k*.06*pe,R.y+y+(mo?.10*k*mo:0),R.z+z+k*.05*(1-am)),CV[1].set(k*.12,.1,1));P.suit('pied_'+h,QA.setFromEuler(EUL.set(le*.45,0,0,'YXZ')));
      // Les bras : ballants, sur le bac, sur le levier du moteur, au chalumeau, ou devant l'oeil
      const pt=M.baudet.points['pince_'+h],e=CV[2].set(pt.x+k*.03,pt.y+.05*sin(ph+(k>0?0:PI))*am,pt.z+.20*sin(ph+(k>0?PI:0))*am);if(ba>.01)e.lerp(CV[3].set(k*.40,.80-.02*sin(ph*2)*am,.44),ba);if(ch>.01)e.lerp(CV[3].set(k*.40,.32+.3*(1-ch),.52),ch);if(kf>.01)e.lerp(CV[3].set(k*.16,.98+.16*lv*(k>0?1:.6),.46+.05*cos(t*3.1)),kf);if(sd>.01)e.lerp(k<0?CV[3].set(-.10,1.18+.06*sin(t*5.3),.58):CV[3].set(.26,1.42,.34),sd);if(pe>.01)e.lerp(P.point('tete',CV[5].set(k>0?.050:-.045,(k>0?1.385:1.300)+.012*sin(t*39+k),k>0?.455:.475),CV[3]),pe);if(mo)e.lerp(CV[3].set(k*.55,.55,.25),mo);e.y+=des*.85*(1-pe);const po=CV[4].set(k*.35,-1,-.6);if(sd>.01&&k>0)po.lerp(CV[5].set(k*.25,-1,-.3),sd);if(pe>.01)po.lerp(CV[5].set(k,-.6,-.2),pe);P.charniere('bras1_'+h,'bras2_'+h,pt,e,po)}
    const cl=(t*.37+this.k*.31)%1;this.oe=mo?max(0,.25-.25*mo)*(.5+.5*sin(t*30)):cl<.03?.05:pe>.5?.55+.45*sin(t*23):1;
    if(ba>.5){const f=CV[3].set(0,.56+.02*sin(ph*2)*am+des*.8,.46);this.monde(f,this.mA);this.mq.copy(this.q)}P.ecrire()}
}
const MURMURES=[['Moins fort, la foreuse. Moins fort.','On nous a dit de creuser. On ne nous a pas dit au-dessus de quoi.','Le Nid est loin. Le Nid est loin. Le Nid est loin.'],['Hier, on nous entendait à six kilomètres. Le Nid est à vingt.','Ne dis pas son nom près du trou. Ça résonne.','Le dernier Baudet qui a vu le Nid ne sait plus compter.','Elles ne viennent pas pour nous. Elles viennent pour que ça s’arrête.'],['Il ne dort plus. Il fait semblant.','J’ai posé l’oreille au sol. Quelque chose a posé la sienne.','Vingt kilomètres. On y est.']];
class Baudets{
  constructor(scene,ombres){doublureBaudet();const m=M.baudet;this.lo=[0,1,2,3].filter(l=>l<m.lods.length).map(l=>new LotActeur(scene,ombres,'baudet',l,NBAU+3,'baudet'));this.lb=M.bac_minerai?[0,1].map(l=>new LotPiece(scene,ombres,'bac_minerai',l,NBAU+12)):null;this.L=Array.from({length:NBAU},(_,i)=>new Baudet(i));/* Un robot tient chaque comptoir : il regarde qui arrive, et rentre quand ca commence */this.V=COMPTOIRS.map((c,i)=>{const b=new Baudet(20+i),u=1.5,w=1.55,x=c.x+cos(c.a)*u+sin(c.a)*w,z=c.z-sin(c.a)*u+cos(c.a)*w;b.naitre(x,z,c.a,'vendeur');b.et='vend';b.x0=x;b.z0=z;b.c0=c.a;return b});this.vider()}
  vider(){for(const b of this.L){b.a=0;b.pv=0;b.et='';b.mo=0;b.fuit=0;b.peur=0;b.bac=0}this.perdus=0;this.livres=0;this.rep=1.15;G_NAV.sale=true}
  // Au debut d'une mission : un ou deux au moteur, les autres portent
  poster(){const n=G_BASE.N.baudets,f=n>4?2:1;this.vider();for(let i=0;i<min(n,NBAU);i++){const fo=i<f,[x,z]=fo?POSTES.foreur[i]:POSTES[i&1?'charge':'depot'][i%3];this.L[i].naitre(x+autour0(.6),z+autour0(.6),fo?POSTES.foreur[i][2]:random()*TAU,fo?'foreur':'porteur')}}
  get debout(){let n=0;for(const b of this.L)if(b.a&&b.pv>0)n++;return n}
  get total(){let n=0;for(const b of this.L)if(b.a)n++;return n}
  // Combien travaillent vraiment au moteur
  get auMoteur(){let n=0;for(const b of this.L)if(b.a&&b.et==='fore')n++;return n}
  // Ce qui a le plus besoin d'etre repare, et ou rien ne rode : d'abord un Baudet a terre, puis la caravane, puis les murs
  aReparer(moi){
    const calme=(x,z,R)=>G_ESSAIM.plusProche(x,sol(x,z),z,R)<0,pris=t=>this.L.some(b=>b!==moi&&b.a&&b.cib&&(b.cib.bau===t||b.cib.e===t)&&(b.et==='soude'||b.et==='marche'));let n=0;for(const b of this.L)if(b!==moi&&b.a&&b.cib&&(b.et==='soude'||b.et==='marche'))n++;if(n>=max(1,this.total-3))return null;
    for(const b of this.L)if(b.a&&b.pv<=0&&b.t>3&&!pris(b)&&calme(b.p.x,b.p.z,13))return {bau:b,x:b.p.x,z:b.p.z,R:.9};
    let m=null,s=0;for(const e of G_FORT.E){if(e.K.ennemi||e.vif>=e.n||!e.vif||pris(e)||e.y>sol(e.x,e.z)+3.2)continue;const q=(1-e.vif/e.n)*(e.coeur?3:1)*(hypot(e.x,e.z)<34?1:.3);if(q>s&&calme(e.x,e.z,15)){s=q;m=e}}if(!m)return null;return {e:m,x:m.x,z:m.z,R:min(m.l,m.p)*.5+.9}}
  // Les Baudets parlent entre eux quand on passe. Toujours a voix basse, toujours du Nid
  murmurer(dt){this.mu=(this.mu??9)-dt;if(this.mu>0||G_P.phase!=='camp')return;const J=G_J.p,b=this.L.find(b=>b.a&&b.pv>0&&hypot(b.p.x-J.x,b.p.z-J.z)<4.2);if(!b)return;this.mu=hasard(24,40);const n=G_P.avancee(),L=n<2?MURMURES[0]:n<7?[...MURMURES[0],...MURMURES[1]]:[...MURMURES[1],...MURMURES[2]],t=choix(L.filter(x=>x!==this.mD));this.mD=t;G_SON?.a(SONS.baudet_bip?'baudet_bip':'ui_survol',b.p.x,b.p.y+1.2,b.p.z,.7,.8);G_HUD?.murmure(t)}
  maj(dt){this.murmurer(dt);for(const b of this.L)if(b.a)b.maj(dt,this);const vu=G_P.phase!=='vague'||G_P.etat==='titre';for(const b of this.V){b.a=vu?1:0;if(!vu)continue;b.an+=dt;b.p.set(b.x0,sol(b.x0,b.z0),b.z0);const J=G_J.p,d=hypot(J.x-b.x0,J.z-b.z0),v=d<13?atan2(J.x-b.x0,J.z-b.z0):b.c0;b.cap=angle(b.cap+lim(angle(v-b.cap),-2.4*dt,2.4*dt));if(d<5&&!b.salue){b.salue=1;G_SON?.a(SONS.baudet_bip?'baudet_bip':'ui_survol',b.p.x,b.p.y+1.2,b.p.z,.8,.9)}else if(d>9)b.salue=0;b.poser(dt)}}
  dessiner(cam){const c=cam.position;for(const l of this.lo)l.debut();if(this.lb)for(const l of this.lb)l.debut();for(const b of [...this.L,...this.V]){if(!b.a)continue;const d=hypot(b.p.x-c.x,b.p.y-c.y,b.p.z-c.z);this.lo[min(this.lo.length-1,d<13?0:d<34?1:d<90?2:3)].ajoute(b.p.x,b.p.y,b.p.z,1,b.q,b.P.ligne,b.pv/170,b.peur>0?1:0,b.oe,b.sou*(.6+.4*random()));if(this.lb&&b.kb>.5)this.lb[d<22?0:1].ajoute(b.mA.x,b.mA.y,b.mA.z,1,b.mq.x,b.mq.y,b.mq.z,b.mq.w,16777215,0,b.k*.13)}
    // Les bacs livres s'empilent pres du camion
    if(this.lb)for(let i=0;i<min(12,this.livres);i++){const x=9.4+(i%3)*.95,z=-3.4-(i/3|0)%2*.7,y=(i/6|0)*.5;QA.setFromAxisAngle(HAUT,.12*((i*7)%5-2));this.lb[hypot(x-c.x,z-c.z)<22?0:1].ajoute(x,sol(x,z)+y,z,1,QA.x,QA.y,QA.z,QA.w,16777215,0,i*.17)}
    for(const l of this.lo)l.fin();if(this.lb)for(const l of this.lb)l.fin()}
}
let G_BAUDETS=null;

// ===== 79-forage.js
// Le forage : la tige tourne, descend, et fait trembler le sol. C'est la duree de la mission, et la raison pour laquelle elles viennent.
// PROF : profondeur atteinte a la fin de chaque mission, en metres. Ce qu'on y trouve change le tas de deblais et l'histoire.
const PROF=[6,14,24,37,52,70,90,110,132,156,182,210,240,272,300],COUCHES=[[0,'sable'],[12,'argile'],[30,'grès'],[62,'fer'],[104,'grès humide'],[126,'l’eau'],[170,'roche noire'],[250,'un vide']];
const doublureBalancier=()=>{if(M.balancier)return;doublureOs('balancier',[['socle','',[0,0,0]],['fleau','socle',[0,3.6,0]],['manivelle','socle',[0,1.5,-1.9]],['bielle','manivelle',[.5,1.5,-1.2]]],[['socle',[0,1.8,0],[.5,3.6,.5]],['socle',[0,.6,-1.8],[1.2,1.2,1.4]],['fleau',[0,3.7,0],[.4,.5,5.6]],['fleau',[0,3.3,2.7],[.5,1.6,.6]],['manivelle',[.4,1.5,-1.6],[.2,.4,1.6]],['bielle',[.55,2.6,-1.6],[.12,2.2,.12]]],{tete:[0,3.2,2.9],maneton:[.5,1.5,-1.2],attache:[0,3.7,-2.3]})};
class Forage{
  constructor(scene,ombres){doublureBalancier();this.lf=M.foret?[0,1].map(l=>new LotPiece(scene,ombres,'foret',l,2)):null;const m=M.balancier;this.lb=[0,1,2,3].filter(l=>l<m.lods.length).map(l=>new LotActeur(scene,ombres,'balancier',l,2,'tour'));this.P=new Pose('balancier');this.an=0;this.vider()}
  vider(){this.actif=0;this.p=0;this.v=0;this.T=60;this.g=0;this.jet=0;this.vit=0;this.t=0;this.dit=0}
  // T : duree prevue de la mission. Le forage avance a son rythme ; il finit vite quand plus rien ne menace
  debuter(g,T_){this.vider();this.actif=1;this.g=g;this.T=T_;this.d0=g?PROF[g-1]:0;this.d1=PROF[g]}
  // Prolonger : cinq metres de plus
  prolonger(T_){this.actif=1;this.p=0;this.T=T_;this.d0=this.d1;this.d1+=5}
  get prof(){return this.actif||this.p?mix(this.d0??0,this.d1??0,this.p):(this.g?PROF[this.g-1]:0)}
  get couche(){let c=COUCHES[0][1];for(const [d,n] of COUCHES)if(this.prof>=d)c=n;return c}
  maj(dt,calme){
    this.t+=dt;const jeu=G_P.phase==='vague'&&G_P.etat==='jeu',titre=G_P.etat==='titre',c=G_P.coeur??1,ouvr=G_BAUDETS.auMoteur,marche=titre||jeu&&this.actif&&this.p<1;
    // Sans personne au moteur, il tourne au ralenti
    const cible=!marche?0:titre?.55:(ouvr?1:.38)*(c<.62?.7:1);this.vit+=(cible-this.vit)*vers(1.4,dt);this.an+=dt*this.vit*2.7;
    if(jeu&&this.actif)this.p=min(1,this.p+dt/this.T*this.vit*(calme?5:1));
    const v=this.vit,J=G_J.p,d=hypot(J.x,J.z);if(v>.05){G_SISMIQUE=max(G_SISMIQUE,.16*v/(1+d*.10));G_SON?.boucle(SONS.foreuse?'foreuse':'generateur',v*(SONS.foreuse?1:.7)/(1+d*.055),.8+.25*v);
      if(random()<dt*9*v){const a=random()*TAU;G_FX.p(FUMEE,cos(a)*.55,Y0+.2,sin(a)*.55,cos(a)*hasard(.4,1.6),hasard(.4,1.5),sin(a)*hasard(.4,1.6),hasard(1.2,2.6),.2,1.7,.50,.38,.25,.26*v,1.1,-.05,0,1)}if(random()<dt*4*v)G_FX.p(DEBRIS,autour0(.4),Y0+.4,autour0(.4),autour0(2.2),hasard(1.5,4),autour0(2.2),.9,.05,.03,.36,.24,.14,1,.1,18,0,1);
      if(random()<dt*10*v)G_FX.p(FUMEE,-2.0,Y0+2.1,1.5,autour0(.2),hasard(1.6,2.6),autour0(.2),hasard(1.2,2.4),.10,1.1,.10,.09,.08,.30*v,.8,-.5)}
    // Vibrations dans la poussiere : le sol sautille autour du trou
    if(v>.3&&random()<dt*8){const a=random()*TAU,r=hasard(1.5,9);G_FX.p(FUMEE,cos(a)*r,Y0+.08,sin(a)*r,0,.5,0,.5,.12,.55,.52,.40,.27,.22,2,0,0,1)}
    if(this.jet>0)this.geyser(dt)}
  // L'eau jaillit : la colonne monte plus haut que le derrick et retombe en pluie
  jaillir(d=11){this.jet=this.jetD=d;G_SON?.j(SONS.geyser?'geyser':'colosse_impact',1);G_FX.sec=max(G_FX.sec,1);G_BASE.eau=1}
  geyser(dt){const u=this.jet/this.jetD,f=min(1,(1-u)*9)*min(1,u*5);this.jet=max(0,this.jet-dt);let n=150*f*dt;while(random()<n){n--;const a=random()*TAU,r=random()*.35,h=hasard(19,27)*f;G_FX.p(GOUTTE,cos(a)*r,Y0+.6,sin(a)*r,autour0(2.6)+U.vent.value.x*1.2,h,autour0(2.6)+U.vent.value.y*1.2,hasard(1.8,3.2),hasard(.07,.24),.06,.46,.58,.62,.9,.18,17,.035)}
    n=46*f*dt;while(random()<n){n--;G_FX.p(FUMEE,autour0(.5),Y0+hasard(1,16)*f,autour0(.5),autour0(1.6),hasard(3,11),autour0(1.6),hasard(1.4,3),.7,hasard(2.6,6),.62,.68,.70,.30,1.3,3.5)}
    G_SON?.boucle(SONS.jet_eau?'jet_eau':'pluie',f*.9);if(random()<dt*14*f){const a=random()*TAU,r=hasard(2,17);G_TERRAIN.marques.poser(cos(a)*r,sin(a)*r,hasard(1,2.6),0,0,0,.25)}}
  dessiner(cam){const c=cam.position,e=G_BASE.etat_,d=hypot(c.x,c.z);if(this.lf){for(const l of this.lf)l.debut();const cy=(this.an*.05)%1,y=-1.6*(cy<.86?cy/.86:1-(cy-.86)/.14);QA.setFromAxisAngle(HAUT,this.an);/* La table reste au sol ; seule la tige tourne et descend. Sous le trepied, plus de la moitie est deja en terre */const L=this.lf[d<30?0:1];L.ajoute(0,Y0-.04,0,1,0,0,0,1,1);L.ajoute(0,Y0-.04+(e?0:-5.6)+y,0,1,QA.x,QA.y,QA.z,QA.w,2);for(const l of this.lf)l.fin()}
    for(const l of this.lb)l.debut();if(e>=2){const P=this.P.repos(),o=P.o,a=this.an*.55,pt=M.balancier.points,r=pt.maneton.clone().sub(o.p[o.i.manivelle]),R=hypot(r.y,r.z);/* Le fleau suit la manivelle : la bielle garde sa longueur a un centimetre pres */P.tourne('fleau',.26*sin(a)+.034*sin(a)**2);P.tourne('manivelle',a);P.calcul();if(pt.attache){const A=P.point('manivelle',pt.maneton,CV[0]),B=P.point('fleau',pt.attache,CV[1]),i=o.i.bielle,D=CV[2].copy(B).sub(A);P.p[i].copy(A);P.q[i].setFromUnitVectors(CV[3].copy(pt.attache).sub(o.p[i]).normalize(),D.normalize())}P.ecrire();QA.setFromAxisAngle(HAUT,2.5);this.lb[min(this.lb.length-1,d<20?0:d<60?1:d<150?2:3)].ajoute(-9.8,sol(-9.8,-9.6)-.05,-9.6,1,QA,P.ligne,1,0,0)}for(const l of this.lb)l.fin()}
}
let G_FORAGE=null;

// ===== 80-heros.js
// Le chasseur de primes : quatre classes, un seul squelette. Le Chasseur bondit, la Crecerelle vole, le Foreur porte une arme par bras, le Convoyeur fait venir le ciel.
// Tous ont l'onde de choc, et presque tous la peur d'etre saisis.
const PVS=54,GRAV=23; // points de vie par segment
// Position de la poignee par rapport aux pieds, arme a la hanche puis a l'epaule. g : comment la main gauche tient l'arme, tw : combien le buste se tourne pour que cette main atteigne la poignee avant (mesure : travail/tenues.js)
const TENUES={pistolet:{h:[-.44,1.66,.44],v:[-.38,1.76,.52],g:'deux',tw:.55},rotatif:{h:[-.43,1.27,.08],v:[-.41,1.34,.12],g:'haute',tw:1},
  fusil:{h:[-.46,1.6,.24],v:[-.42,1.74,.26],g:'poignee',tw:1.08},dispersion:{h:[-.46,1.58,.24],v:[-.42,1.72,.26],g:'poignee',tw:1.08},flamme:{h:[-.46,1.5,.24],v:[-.42,1.62,.26],g:'poignee',tw:1.08},roquette:{h:[-.46,1.84,.24],v:[-.42,1.88,.26],g:'poignee',tw:1.08},arc:{h:[-.46,1.56,.24],v:[-.42,1.68,.26],g:'poignee',tw:1.08},precision:{h:[-.46,1.61,.24],v:[-.42,1.74,.26],g:'poignee',tw:1.08},rail:{h:[-.46,1.61,.24],v:[-.42,1.74,.26],g:'poignee',tw:1.08},trou:{h:[-.46,1.54,.24],v:[-.42,1.66,.26],g:'poignee',tw:1.08},
  carabine:{h:[-.46,1.61,.24],v:[-.42,1.74,.26],g:'fut',tw:1.08},chasse:{h:[-.46,1.58,.24],v:[-.42,1.72,.26],g:'fut',tw:1.08},riveteuse:{h:[-.46,1.5,.24],v:[-.42,1.62,.26],g:'poignee',tw:1.08},pm:{h:[-.45,1.6,.30],v:[-.41,1.73,.34],g:'fut',tw:.95},
  // Crecerelle et Convoyeur. Le poste radio se tient d'une main, l'autre reste libre
  lance:{h:[-.42,1.46,.16],v:[-.40,1.64,.20],g:'poignee',tw:1.02},rayon:{h:[-.44,1.52,.24],v:[-.42,1.68,.26],g:'poignee',tw:1.05},essaim:{h:[-.44,1.60,.24],v:[-.42,1.72,.26],g:'poignee',tw:1.02},plasma:{h:[-.44,1.42,.22],v:[-.42,1.56,.24],g:'poignee',tw:1.02},ventouse:{h:[-.45,1.52,.26],v:[-.42,1.66,.28],g:'poignee',tw:1.0},balise:{h:[-.42,1.60,.50],v:[-.36,1.78,.56],g:'libre',tw:.18}};
const tenue=f=>TENUES[f]||TENUES[MODF[f]]||TENUES.fusil;
const QMD=new T.Quaternion().setFromRotationMatrix(new T.Matrix4().makeBasis(new V3(1,0,0),new V3(0,0,-1),new V3(0,1,0))),QMG=new T.Quaternion().setFromAxisAngle(AXZ,-2.1),QMH=new T.Quaternion().setFromAxisAngle(AXZ,-.7),PIV=new V3(-.05,1.62,-.02),QI=new T.Quaternion(),QM2=new T.Quaternion().setFromAxisAngle(new V3(0,1,0),-.96).multiply(QMD);
class Heros{
  constructor(scene,ombres){
    this.corps={};for(const k of CLE){const n=M[CLASSES[k].corps]?.os?CLASSES[k].corps:'rempart';this.corps[k]={n,lots:[0,1].map(l=>new LotActeur(scene,ombres,n,l,1,'heros')),pose:new Pose(n),pts:M[n].points}}
    this.mains=[0,1].map(()=>({pArme:new V3(),bouche:new V3(),dirTir:new V3(),qArme:new T.Quaternion()}));for(const k of ['p','v','pArme','bouche','dirTir','point','camPos','off','tete','ac'])this[k]=new V3();this.camDir=new V3(0,0,-1);this.q=new T.Quaternion();this.qArme=new T.Quaternion();
    this.lampe=new T.SpotLight(0xffe9cc,0,130,.44,1,.72);scene.add(this.lampe,this.lampe.target);this.couteau=M.couteau&&!M.couteau.os?new LotPiece(scene,ombres,'couteau',0,1):null;this.naitre(2.6,-19);
  }
  // La reserve d'energie de la Crecerelle depend de son reacteur
  // Sans propulseur, le dos est nu ; un seul monte d'abord, puis la paire
  revetir(P,cl,rg){for(let i=0;i<P.e.length;i++)P.e[i]=1;if(cl==='v'){if(rg<2)P.e[P.i('nacelle_g')]=P.e[P.i('nacelle_d')]=rg?.8:.55}else{if(rg<1)P.e[P.i('nacelle_g')]=0;if(rg<(cl==='f'?1:2))P.e[P.i('nacelle_d')]=0}}
  reacteur(S){this.RE={cap:(S?.cap||70)*(this.K?.cap||1),vol:S?.vol||1.15,rec:S?.rec||.85,panne:S?.panne||.8};this.enM=this.RE.cap;this.en=this.enM;this.panne=0;this.enT=0}
  // Tout ce qui puise dans la jauge passe par ici. A zero : panne, jusqu'a ce qu'elle soit pleine
  depenser(c){if(this.cl!=='v')return true;if(this.panne||this.en<=0)return false;this.en-=c;this.enT=.28;if(this.en<=0){this.en=0;this.panne=1;G_SON?.j(sonOu('panne','segment_perdu'),1.1);G_HUD?.dire('Panne',1.2);G_FX.p(ONDE,this.p.x,this.p.y+1.2,this.p.z,0,0,0,.3,.3,2.6,1.4,.4,.2,.8);for(let i=0;i<10;i++)G_FX.p(ETINCELLE,this.p.x,this.p.y+1.5,this.p.z,autour0(6),hasard(0,5),autour0(6),.6,.04,.01,3,1.4,.5,1,1,12,.03)}return true}
  naitre(x,z,cl='c'){
    const K=this.K=habit(cl),C=this.corps[cl];this.cl=cl;this.ech=K.ech;this.vieM=K.vie;this.lots=C.lots;this.pose=C.pose;this.pts=C.pts;for(const k of CLE)if(k!==cl)for(const l of this.corps[k].lots){l.debut();l.fin()}this.reacteur(null);
    Object.assign(this,{tir2:false,bouc:null,pilote:null,enVol:0,volA:0,elanT:0,elanC:0,pouC:2,pouH:2,pouCT:0,pouHT:0,pousT:0,pousC:0,gestuelle:0,ailes:0,vitP:0});
    Object.assign(this,{lacet:PI,tangage:.02,vie:K.vie,mort:0,saisi:null,immun:0,intouchable:0,sol:true,bonds:K.bonds,bondT:0,ph:0,pied:0,vit:0,an:0,airA:0,bas:0,kick:0,kz:0,zoom:0,camD:2.7,sprintT:0,charge:0,ondeT:0,onde:0,depuis:9,deg:0,sucs:0,suie:0,gaz:0,secoue:0,tir:false,vise:false,sonne:0,acideT:0,fov:62,rx:0,ry:0,suiv:[],lum:0,visiere:0,gren:0,cote:1,camM:0,chute:0,nMort:0,saut:0,sautT:9,rebord:null,visG:0,montee:null,monA:0,haut:0,pied_:null,lunette:0,air:0,bourreau:null,oy:undefined});
    this.p.set(x,praticable(x,z),z);this.v.set(0,0,0);this.off.set(...TENUES.fusil.h);this.revetir(this.pose,cl,K.rg);
  }
  // Le sol ou les murs ont pu changer pendant qu'on batissait : il se retrouve dessus et dehors, jamais dedans
  degager(){const p=this.p;p.y=max(p.y,sol(p.x,p.z));for(let k=0;k<12;k++){const x=p.x,z=p.z,y=G_FORT.contact(p,.44,2.25,.55);if(hypot(p.x-x,p.z-z)<.002){if(p.y<y)p.y=y;break}p.y=max(p.y,sol(p.x,p.z))}this.v.set(0,0,0);this.oy=undefined}
  // Tuer repare : chaque mort de sa main rend un peu d'armure. Attaquer sauve, reculer non
  nourrir(k){if(!this.mort&&!this.saisi)this.vie=min(this.vieM,this.vie+k*G_P.dif.v*(this.cl==='v'?1.7:1))}
  // ---------- Coups recus
  recul(r,lat=.5){this.kick=min(1.8,this.kick+r*.30);const v=this.vise?.72:1;this.ry+=r*.0105*v;this.rx+=autour0(r*.0060*v*lat)}
  secouer(f){this.secoue=min(1.25,this.secoue+f)}
  // Usure continue : feu, acide, foudre
  user(v,genre,vu=.4){if(this.pilote){this.pilote.blesser(v*70);return}if(this.mort||this.saisi||this.dieu||this.intouchable>0||G_P?.gagne||G_P&&G_P.phase!=='vague')return;this.vie-=v;this.depuis=0;this.deg=max(this.deg,vu);if(this.vie<=0)this.mourir(genre)}
  brulerAcide(dt){this.acideT-=dt;this.user(dt*.32,'acide',.45);this.visiere=max(this.visiere,.25);if(this.acideT<0){this.acideT=.55;G_SON?.j('acide_impact',.5,1.3);this.deg=.8}}
  blesser(d,x,z,pousse=0,genre='coup'){
    if(this.pilote){this.pilote.blesser(d*1.4);this.deg=max(this.deg,.18);this.secouer(.12);return}if(!this.mort&&!this.saisi&&!(this.grace>0)&&G_ARMES.parer(this,d,x,z,genre)){this.grace=.12;return}
    if(this.mort||this.saisi||this.intouchable>0||this.grace>0||this.dieu||G_P?.gagne||G_P&&G_P.phase!=='vague')return;this.grace=.30;if(genre==='acide')d*=.8;if(this.cl==='v')d*=.78;const av=ceil(this.vie-1e-4);this.vie-=d/PVS;this.depuis=0;this.deg=min(1,this.deg+.35+d/60);this.secouer(.25+d/70);const a=atan2(x-this.p.x,z-this.p.z);G_HUD?.direction(a);if(this.cl==='f')pousse*=.35;if(pousse){this.v.x-=sin(a)*pousse;this.v.z-=cos(a)*pousse;if(pousse>12){this.v.y=5;this.sol=false}}
    this.rx+=autour0(.05);this.ry+=hasard(-.02,.05);G_SON?.j('coup',.8,hasard(.9,1.1));if(genre==='coup'){for(let i=0;i<9;i++)G_FX.p(ETINCELLE,this.p.x+sin(a)*.4,this.p.y+hasard(1,1.9),this.p.z+cos(a)*.4,sin(a)*hasard(1,6)+autour0(4),hasard(0,6),cos(a)*hasard(1,6)+autour0(4),.45,.04,.015,3,1.9,.7,1,1,16,.03)}
    if(this.vie<=0)this.mourir(genre);else if(ceil(this.vie-1e-4)<av){G_SON?.j('segment_perdu',1);this.flashSeg=1}
  }
  souffle(x,y,z,R){const dx=this.p.x-x,dy=this.p.y+1-y,dz=this.p.z-z,d=hypot(dx,dy,dz);if(this.pilote)return;if(d<R*1.3&&!this.mort&&!this.saisi){const f=(1-d/(R*1.3))*(this.cl==='f'?.55:1),l=hypot(dx,dz)||1;this.v.x+=dx/l*15*f;this.v.z+=dz/l*15*f;this.v.y=max(this.v.y,8*f);this.sol=false;if(!this.dieu&&G_P?.phase==='vague')this.vie=max(.05,this.vie-.55*f*(d<R?1:.4));this.depuis=0;this.deg=max(this.deg,f);this.suie=min(1,this.suie+.35*f)}this.secouer(min(1,R*1.6/(6+d))*.9)}
  // ---------- Saisie : une fourmi le prend par la taille et le souleve
  saisir(i){
    if(this.mort||this.saisi||this.pilote||this.cl==='f'||this.enVol||this.immun>0||this.intouchable>0||this.dieu||fEsp[i]===2||!G_P?.peutSaisir())return false;
    const dx=this.p.x-fX[i],dz=this.p.z-fZ[i],cap=atan2(dx,dz);fEt[i]=5;fMode[i]=0;fSon[i]=0;fVX[i]=fVY[i]=fVZ[i]=0;const y=praticable(fX[i],fZ[i]);this.saisi={i,g:fGen[i],t:0,pv:100,po:0,mord:1.8,cap,y0:fY[i],y,s:random()*9,dos:cos(this.lacet-cap)>0,w:0,k:0,stab:0};
    this.cote=random()<.5?1:-1;this.v.set(0,0,0);this.sol=false;this.sprint=false;this.sprintT=this.charge=0;G_SON?.j('saisie',1.2);G_SON?.a('mandibules',this.p.x,this.p.y+1,this.p.z,1.2);this.secouer(1);this.deg=1;G_TEMPS.ralentir(.32,.5);G_P.saisies++;G_P.saisV=(G_P.saisV||0)+1;this.camM=0;return true;
  }
  // Pose la bete et le corps : elle se cabre, le secoue ; il pend entre ses mandibules
  tenir(S,dt,force){
    const i=S.i,e=fEsp[i],E=ESP[e],s=fEch[i],m=M[E.n],P=m.points.prise,O=m.os.p[1],t=S.t,l=doux(t/.38),se=rampe(t,.25,.7)*force;S.w+=dt*(11+4*sin(t*2.3));const w=S.w+S.s;
    fCap[i]=S.cap+(sin(w)*.40+sin(w*.53)*.16)*se;fTet[i]=mix(.10,-.62,l)+sin(w*1.31)*.26*se;const c=.30*l+.07*sin(w*.7)*se,sc=sin(fCap[i]),cc=cos(fCap[i]);fNX[i]=-sc*sin(c)+cc*.10*sin(w)*se;fNZ[i]=-cc*sin(c)-sc*.10*sin(w)*se;fNY[i]=cos(c);const n=1/hypot(fNX[i],fNY[i],fNZ[i]);fNX[i]*=n;fNY[i]*=n;fNZ[i]*=n;
    fY[i]=mix(S.y0,S.y,min(1,t*5))+.28*l*s*E.h;fMand[i]=.20+.10*sin(w*2)*se;fAm[i]=.25*se;fPh[i]=(fPh[i]+dt*.8*se)%1;fRep[i]=2;
    G_ESSAIM.orienter(i,fQ,i*4);QA.set(fQ[i*4],fQ[i*4+1],fQ[i*4+2],fQ[i*4+3]);const a=fTet[i],ca=cos(a),sa=sin(a),y=P.y-O.y,z=P.z-O.z;const pr=T1.set(P.x,O.y+y*ca-z*sa,O.z+y*sa+z*ca).multiplyScalar(s).applyQuaternion(QA);pr.x+=fX[i];pr.y+=fY[i];pr.z+=fZ[i];
    // Inertie : le buste et les jambes trainent derriere le mouvement
    const v=T2.copy(pr).sub(S.pr||pr).divideScalar(max(dt,1e-3));S.pr=(S.pr||new V3()).copy(pr);this.ac.lerp(v,vers(9,dt));const ya=S.cap+(S.dos?0:PI)+sin(w)*.25*se,cy=cos(ya),sy=sin(ya),lx=this.ac.x*cy-this.ac.z*sy,lz=this.ac.x*sy+this.ac.z*cy;
    S.px=(S.px||0)+(lim(-lz*.10,-1.1,1.1)+(S.dos?.55:-.45)*l-(S.px||0))*vers(10,dt);S.pz=(S.pz||0)+(lim(lx*.10,-1,1)-(S.pz||0))*vers(10,dt);
    this.q.setFromEuler(EUL.set(S.px,ya,S.pz,'YXZ'));const tp=T3.copy(this.pts.taille_prise).applyQuaternion(this.q),b=T4.copy(pr).sub(tp),k=min(1,t/.22);this.p.lerp(b,k<1?k*k*.6+.1:1);this.lacet=ya;
  }
  lutte(dt,actif){
    const S=this.saisi,i=S.i;if(fGen[i]!==S.g||fEt[i]!==5){this.liberer(null);return}S.t+=dt;this.tenir(S,dt,1);this.depuis=0;this.secouer(dt*1.6);
    const sy=actif&&(appuye('KeyF','KeyE','Space')||this.bot?.poignarde);S.po=sy?S.po+dt/.7:max(0,S.po-dt*1.2);if(sy&&(S.stab-=dt)<0){S.stab=.23;S.k++;G_SON?.j('poignard',1,hasard(.9,1.15));const c=this.tetePrise(S);G_FX.sucs(c.x,c.y,c.z,autour0(.6),.5,autour0(.6),.6,.6);this.sucs=min(1,this.sucs+.22);this.visiere=min(1,this.visiere+.25);this.secouer(.2)}
    if(S.po>=1||S.pv<=0){this.liberer(S.po>=1?'poignard':'tir');return}
    if(S.t>=S.mord){S.k2=(S.k2||0)+1;S.mord+=S.k2===1?.95:.8;this.vie-=S.k2>=3?9:1;this.deg=1;this.secouer(.7);G_SON?.j('devore',1.1,hasard(.9,1.1));G_SON?.j('segment_perdu',.8);this.debris(6);if(!S.aide&&S.t>2.6){S.aide=1;this.inviter(1)}if(this.dieu)this.vie=this.vieM;if(this.vie<=0){this.vie=0;this.mourir('devore')}}
    this.invites(dt,.7);
  }
  tetePrise(S){const i=S.i,m=M[ESP[fEsp[i]].n],o=new V3().copy(m.points.gueule).multiplyScalar(fEch[i]);QB.set(fQ[i*4],fQ[i*4+1],fQ[i*4+2],fQ[i*4+3]);return o.applyQuaternion(QB).add(T5.set(fX[i],fY[i]+.4,fZ[i]))}
  liberer(par){
    const S=this.saisi;this.saisi=null;this.immun=45;this.intouchable=1.3;this.sonne=.35;this.q.setFromAxisAngle(HAUT,this.lacet=S.cap+PI);this.tangage=-.05;this.v.set(sin(S.cap)*7,5,cos(S.cap)*7);const y=praticable(this.p.x,this.p.z);if(this.p.y<y)this.p.y=y;this.camM=1;
    const L=[S.i,...this.suiv.map(q=>q.i)];this.suiv=[];for(const i of L)if(fEt[i]===5){fEt[i]=1;fPV[i]=1;fRep[i]=2;if(i===S.i&&par){const c=this.tetePrise(S);G_FX.sucs(c.x,c.y,c.z,-sin(S.cap),.6,-cos(S.cap),2.2,1.3);fMas[i]|=64;G_MORCEAUX.ant(i,6,{dx:-sin(S.cap),dz:-cos(S.cap),pousse:14,haut:9});G_ESSAIM.blesser(i,1e6,{genre:'plomb',dx:-sin(S.cap),dz:-cos(S.cap),pousse:20,haut:7})}else fPV[i]=fPM[i]}
    if(par){this.sucs=1;this.visiere=1;G_SON?.j('eclate',1.2,.85);G_SON?.j('craque',1.1,.8);G_TEMPS.ralentir(.4,.35);G_P?.arrache(par);G_ESSAIM.zone(this.p.x,this.p.y+.5,this.p.z,5.5,8,{pousse:20,haut:7,brule:false,sonne:1})}
  }
  // D'autres viennent se le disputer
  inviter(n){const L=[];G_ESSAIM.autour(this.p.x,this.p.z,16,(i,r)=>{if(fEsp[i]===0&&fEt[i]===1)L.push([r,i])});L.sort((a,b)=>a[0]-b[0]);for(const [,i] of L.slice(0,n)){fEt[i]=5;fMode[i]=0;const c=(this.saisi||this.bourreau)?.cap??0,k=this.suiv.length;this.suiv.push({i,g:fGen[i],a:c+[PI,1.75,-1.75,PI*.55][k%4]+autour0(.15),t:0})}}
  invites(dt,force){for(const q of this.suiv){const i=q.i;if(fGen[i]!==q.g||fEt[i]!==5)continue;q.t+=dt;const s=fEch[i],d=2.75*s,x=this.p.x+sin(q.a)*d,z=this.p.z+cos(q.a)*d,k=vers(5,dt),ox=fX[i],oz=fZ[i];fX[i]+=lim(x-ox,-9*dt,9*dt);fZ[i]+=lim(z-oz,-9*dt,9*dt);fY[i]+=(praticable(fX[i],fZ[i])+.1-fY[i])*vers(9,dt);const v=hypot(fX[i]-ox,fZ[i]-oz)/max(dt,1e-3);fPh[i]=(fPh[i]+v*dt*.42)%1;fAm[i]=min(1,v/5);fCap[i]+=angle(q.a+PI-fCap[i])*k;const pr=hypot(x-fX[i],z-fZ[i])<.8,w=q.t*12+q.a*3;fMand[i]=pr?.35+.35*sin(w):.8;fTet[i]=pr?-.34+.22*sin(w*.7)*force:-.2;const c=pr?.16+.05*sin(w*.5):0;fNX[i]=-sin(fCap[i])*sin(c);fNZ[i]=-cos(fCap[i])*sin(c);fNY[i]=cos(c)}}
  debris(n){const p=this.p;for(let i=0;i<n;i++){const c=random()<.6?[.62,.60,.54]:random()<.5?[.55,.17,.03]:[.05,.05,.055];G_FX.p(DEBRIS,p.x+autour0(.3),p.y+hasard(1,1.7),p.z+autour0(.3),autour0(6),hasard(2,8),autour0(6),hasard(1,2),hasard(.05,.13),.05,...c,1,.2,21,0,1)}for(let i=0;i<n*2;i++)G_FX.p(GOUTTE,p.x,p.y+1.3,p.z,autour0(5),hasard(1,6),autour0(5),hasard(.5,1.1),hasard(.03,.09),.02,.30,.012,.008,1,.3,21,.03);G_FX.p(FUMEE,p.x,p.y+1.3,p.z,autour0(1),1,autour0(1),.7,.3,1.4,.22,.012,.01,.6,2)}
  // ---------- La mort : elles le devorent
  mourir(genre){
    if(this.mort)return;if(G_P?.gagne){this.vie=max(.2,this.vie);return}this.vie=0;this.mort=.001;this.genre=genre;G_SON?.mourir?.();G_TEMPS.ralentir(.35,.9);if(this.saisi){this.bourreau=this.saisi;this.saisi=null;this.bourreau.t=max(this.bourreau.t,.7)}else{this.bourreau=null}this.camM=this.bourreau?1:0;this.etapes=[1.5,2.5,3.4,4.3];G_P?.perdu();
  }
  agonie(dt){
    this.mort+=dt;const t=this.mort;this.deg=max(this.deg,.35);
    if(!this.bourreau&&t>.7&&t<3){let m=-1,b=30*30;G_ESSAIM.autour(this.p.x,this.p.z,30,(i,r)=>{if(fEsp[i]===0&&r<b){b=r;m=i}});
      if(m>=0){const d=sqrt(b);if(d>3.2){const k=min(1,11*dt/d);fX[m]+=(this.p.x-fX[m])*k;fZ[m]+=(this.p.z-fZ[m])*k}else{const cap=atan2(this.p.x-fX[m],this.p.z-fZ[m]);fEt[m]=5;this.bourreau={i:m,g:fGen[m],t:0,cap,y0:fY[m],y:praticable(fX[m],fZ[m]),s:random()*9,dos:cos(this.lacet-cap)>0,w:0,po:0,pv:1e9};G_SON?.j('saisie',1)}}}
    const S=this.bourreau;if(S&&fGen[S.i]===S.g&&fEt[S.i]===5){S.t+=dt;this.tenir(S,dt,1.15);if(S.t>.5&&!this.suiv.length)this.inviter(3);this.invites(dt,1);
      if(this.etapes.length&&S.t>.7&&t>this.etapes[0]){this.etapes.shift();const P=this.pose,L=[['bras1_g','bras2_g','main_g'],['cuisse_d','tibia_d','pied_d'],['tete'],['cuisse_g','tibia_g','pied_g']][this.nMort++%4];for(const n of L)P.e[P.i(n)]=0;this.debris(12);G_SON?.j('devore',1.2,hasard(.8,1.1));G_SON?.j('gicle',1);this.secouer(.6);this.visiere=0}}
    else{ // Pas encore attrape : il tombe a genoux, puis au sol
      this.v.x*=exp(-dt*4);this.v.z*=exp(-dt*4);this.v.y-=GRAV*dt;this.p.addScaledVector(this.v,dt);const y=G_FORT.contact(this.p,.4,1);if(this.p.y<y){this.p.y=y;this.v.y=0}this.q.setFromAxisAngle(HAUT,this.lacet)}
  }
  // ---------- Un pas de jeu. dt : temps du jeu ; dr : temps reel, pour la vue
  maj(dt,dr,actif){
    const a=G_ARMES.a,S=this.cl==='f'?null:a?.s,p=this.p,v=this.v;if(this.bouc&&(this.bouc.t-=dt)<=0)this.bouc=null;this.immun=max(0,this.immun-dt);this.intouchable=max(0,this.intouchable-dt);this.grace=max(0,(this.grace||0)-dt);
    if(actif&&!this.bot){const z=mix(1,(S?.loupe||40)/(this.lunette>.3?this.gros||1:1)/62,this.zoom)*(G_P?.reg.sens??1)*.0021;if(!this.saisi&&!this.mort){this.lacet=angle(this.lacet-souris.dx*z);this.tangage=lim(this.tangage-souris.dy*z*(G_P?.reg.inv?-1:1),-1.3,1.25)}this.tir=souris.g||appuyeA('Tir');const dr_=(souris.d||appuyeA('Vise'));this.vise=false;this.tir2=false;if(this.cl==='f'||this.pilote)this.tir2=dr_;else if(a?.f==='ventouse'){if(appuyeA('Vise'))G_ARMES.detoner()}else this.vise=souris.d}else if(!this.bot)this.tir=this.vise=this.tir2=false;souris.dx=souris.dy=0;
    // Recul : la vue monte d'un coup puis revient presque a sa place
    const kr=vers(34,dr),rt=exp(-dr*7.5);this.recX=(this.recX||0)*rt+this.rx*kr;this.recY=(this.recY||0)*rt+this.ry*kr;this.rx-=this.rx*kr;this.ry-=this.ry*kr;
    if(this.mort)this.agonie(dt);else if(this.saisi)this.lutte(dt,actif);else if(this.pilote)this.piloter(dt,actif);else this.bouger(dt,actif,S);if(this.cl==='v')this.energie(dt);
    this.zoom+=((this.vise&&!this.sprint&&!this.saisi&&!this.mort?1:0)-this.zoom)*vers(14,dr);this.kick*=exp(-dt*12);this.deg=max(0,this.deg-dr*1.25);this.secoue=max(0,this.secoue-dr*1.9);this.bas*=exp(-dt*8);this.sucs=max(0,this.sucs-dt*.012);this.suie=max(0,this.suie-dt*.01);this.visiere=max(0,this.visiere-dr*.16);this.flashSeg=max(0,(this.flashSeg||0)-dr*2);this.gren=max(0,this.gren-dt/.5);
    this.depuis+=dt;if(!this.mort&&this.depuis>2.8&&this.vie<this.vieM){const c=ceil(this.vie-1e-4);if(this.vie<c)this.vie=min(c,this.vie+.55*dt)}
    this.camera(dr);this.animer(dt);
  }
  bouger(dt,actif,S){
    const p=this.p,v=this.v,k=(...c)=>actif&&appuye(...c)?1:0;let av=k('KeyW','ArrowUp')-k('KeyS','ArrowDown'),la=k('KeyD','ArrowRight')-k('KeyA','ArrowLeft');if(this.bot){av=this.bot.av||0;la=this.bot.la||0}const l=hypot(av,la);if(l>1){av/=l;la/=l}
    const fx=sin(this.lacet),fz=cos(this.lacet),dx=fx*av-fz*la,dz=fz*av+fx*la,K=this.K,cl=this.cl;this.sonne=max(0,this.sonne-dt);
    this.sprint=K.course>0&&(k('ShiftLeft','ShiftRight')||this.bot?.court)&&av>.3&&!this.vise&&!this.tir&&this.sonne<=0&&!(S?.lent&&this.tir);this.sprintT=this.sprint&&this.sol?min(.8,this.sprintT+dt):max(0,this.sprintT-dt*(this.tir?7:3));
    let vm=(this.sprint?K.course:K.pas*(this.vise?.60:this.tir&&cl!=='f'?.82:1))*(S?.lent&&(this.tir||this.vise)?S.lent:1)*(this.sonne>0?.3:1);if(cl==='f'){vm*=this.bouc?this.bouc.lent:1;for(const s of G_ARMES.deux)if(s?.tirait&&s.s.lent)vm*=s.s.lent}if(this.enVol)vm=this.vise?8:13.2;const n=LISSE[icm(p.x,p.z)]?HAUT:normaleDe(HS,p.x,p.z,T1,.6),pe=l>.05?-(n.x*dx+n.z*dz)/max(n.y,.3)/max(l,.1):0;if(this.sol)vm*=pe>0?1/(1+pe*.65):1+min(.15,-pe*.15);
    const e=this.elanT>0||this.pousT>0?vers(.6,dt):vers(this.sol?(l>.05?cl==='f'?2.6:8.5:cl==='f'?6:11):this.enVol?3.4:cl==='v'?1.2:1.7,dt);v.x+=(dx*vm-v.x)*e;v.z+=(dz*vm-v.z)*e;if(this.sol&&n.y<.62){v.x+=n.x*22*dt;v.z+=n.z*22*dt}
    // Bond : deux reserves
    if(this.bonds<K.bonds){this.bondT+=dt;if(this.bondT>2.1){this.bondT=0;this.bonds++;G_SON?.j('ui_survol',.5,.7)}}
    const to=G_FORT.tourDe(p);this.haut=p.y>sol(p.x,p.z)+4.2&&(LISSE[icm(p.x,p.z)]||G_FORT.surTour(p))&&(this.sol||this.haut&&(this.air||0)<1.3)?1:0;if(cl==='v')this.voler(dt,actif,l,dx,dz);else if(cl==='f')this.propulser(dt,actif,l,dx,dz);if(this.montee&&!this.montee.T&&!to&&!(this.monA>0)&&hypot(p.x-this.montee.x,p.z-this.montee.z)<5)this.montee=null;this.pied_=to&&!this.haut?to:null;
    if((cl==='c'||cl==='a')&&!K.bonds&&!this.pied_&&this.sol&&(actif&&appuyeA('Space')||this.bot?.saute)&&this.sonne<=0){/* A la force des jambes */v.y=7.4;this.sol=false;this.air=.01;this.sautT=0;this.saut=1;G_SON?.j('saut',.8,hasard(.95,1.05));G_FX.poussiere(p.x,p.y,p.z,1.4,4)}
    else if((K.bonds||this.pied_&&cl!=='v'&&cl!=='f')&&(actif&&appuyeA('Space')||this.bot?.saute)&&(this.bonds>0||this.pied_)&&this.sonne<=0){this.bonds=max(0,this.bonds-1);const elan=this.pied_,second=!this.sol&&!elan;this.saut=second?2:1;this.sautT=0;this.sol=false;this.air=.01;v.y=second?12.2:11.4;if(elan){this.montee=elan;this.monA=.9;this.bonds=min(K.bonds,max(1,this.bonds));v.y=2}const w=elan?0:l>.1?max(hypot(v.x,v.z),13.5):0;if(w){v.x=dx/l*w;v.z=dz/l*w}this.gaz=K.bonds?second||elan?1.25:.45:0;this.secouer(second?.24:.12);if(second){G_SON?.j(SONS.bond2?'bond2':'reacteur',1,hasard(.95,1.05));G_FX.p(ONDE,p.x,p.y+.9,p.z,0,0,0,.26,.4,3.2,.5,.95,1.8,.9);for(let i=0;i<14;i++){const a=i/14*TAU;G_FX.p(FUMEE,p.x+cos(a)*.5,p.y+.7,p.z+sin(a)*.5,cos(a)*9+v.x*.3,-7,sin(a)*9+v.z*.3,hasard(.4,.8),.25,1.7,.52,.53,.56,.5,2.6)}G_FX.lumiere(p.x,p.y+.5,p.z,130,.5,.78,1,18,6)}else{G_SON?.j('saut',1,hasard(.95,1.05));if(elan)G_SON?.j(K.bonds?'reacteur':sonOu('hisse','armure'),.9);G_FX.poussiere(p.x,p.y,p.z,2.4,9)}}
    this.sautT+=dt;if(this.rebord){this.hisser(dt);return}
    // Un rebord a portee de main : il l'attrape et se hisse
    if(!this.sol&&!this.enVol&&v.y<7.2&&(this.sautT>.14||this.montee)&&!(this.monA>0)&&this.sonne<=0){let ax=dx,az=dz,ok=l>.35;if(this.montee){const o=this.montee,h=hypot(o.x-p.x,o.z-p.z)||1;ax=(o.x-p.x)/h;az=(o.z-p.z)/h;ok=!o.T&&p.y>o.y+o.h-2.9;const u=max(abs(ax),abs(az));if(u>.8){if(abs(ax)>abs(az)){ax=sign(ax);az=0}else{az=sign(az);ax=0}}}if(ok)this.chercherRebord(ax,az)}
    if(this.montee){ // D'abord sortir de dessous la plate-forme, puis monter le long du bord, puis revenir au centre
      const o=this.montee,c=cos(o.a),s=sin(o.a),X=p.x-o.x,Z=p.z-o.z;let u=X*c-Z*s,w=X*s+Z*c;const k=max(abs(u),abs(w))||1,R=o.R||3.75,vers_=(a,b,q)=>{const tx=o.x+a*c+b*s,tz=o.z-a*s+b*c;v.x=lim((tx-p.x)*q,-15,15);v.z=lim((tz-p.z)*q,-15,15)};
      if(this.monA>0){this.monA-=dt;if(k>=R-.25||p.y>o.y+o.h){this.monA=0;v.y=sqrt(2*GRAV*max(1.2,o.y+o.h+(o.T?1.75:-.7)-p.y))}else{v.y=GRAV*dt+.4;abs(u)>abs(w)?vers_(sign(u||1)*R,abs(abs(w)-R+1.15)<.9?w*.3:w,11):vers_(abs(abs(u)-R+1.15)<.9?u*.3:u,sign(w||1)*R,11);if(this.monA<=0)this.montee=null}}
      else if(this.sol&&v.y<=0||v.y<-6&&p.y<o.y+o.h-1)this.montee=null;
      else if(p.y<o.y+o.h+.95&&v.y>0)vers_(u*(R-.1)/k,w*(R-.1)/k,9);
      else{const h=hypot(X,Z)||1,q=h>1.4?7.5:0;v.x=-X/h*q;v.z=-Z/h*q;if(!q)this.montee=null}}
    this.gaz=max(0,this.gaz-dt*2.6);v.y-=GRAV*(cl==='v'&&!this.panne&&!this.sol?.62:1)*dt;p.addScaledVector(v,dt);p.x=lim(p.x,-240,240);p.z=lim(p.z,-240,240);
    const y=this.montee&&this.monA>0?max(sol(p.x,p.z),p.y-.01):G_FORT.contact(p,.44,2.25,this.sol?.55:.38);if(v.y>0&&!(this.montee&&this.monA>0)&&p.y+2.2>G_FORT.plafond){p.y=G_FORT.plafond-2.2;v.y=0}
    if(p.y<=y+(this.sol&&v.y<=0?.45:0)){if(!this.sol){const w=-v.y;if(w>7){this.bas=min(1,w/20);G_SON?.j('atterrit',min(1.2,w/16));G_FX.poussiere(p.x,y,p.z,2.4,8);this.secouer(min(.7,w/34));if(w>14&&cl!=='v')this.ecraserSol(cl==='f'?w*1.35:w)}}p.y=mix(p.y,y,p.y<y?1:vers(22,dt));if(p.y<y)p.y=y;v.y=0;this.sol=true;this.air=0}else{this.sol=false;this.air=(this.air||0)+dt}
    // Charge d'epaule : lance, il renverse les ouvrieres et passe au travers
    this.charge=this.sprintT>.55&&hypot(v.x,v.z)>8||this.pousT>0?1:0;if(cl!=='v'&&(this.charge||!this.sol&&hypot(v.x,v.z)>11)){const m=G_ESSAIM.plusProche(p.x+v.x*.10,p.y,p.z+v.z*.10,1.9,i=>fT[i]>.2&&fSon[i]<.6);if(m>=0){const w=hypot(v.x,v.z)||1,gros=fEsp[m]===1;G_ESSAIM.blesser(m,(gros?60:34)*(cl==='f'?2:1),{genre:'plomb',dx:v.x/w+autour0(.3),dz:v.z/w+autour0(.3),pousse:gros?20:17,haut:8,sonne:1});G_SON?.j('epaule',.9,hasard(.9,1.1));G_SON?.a('craque',p.x,p.y+1,p.z,.8);this.secouer(.22);const f=gros?.1:.88;v.x*=f;v.z*=f;if(gros)this.sprintT=0;this.immuneC=.25}}
    // Onde de choc de l'armure
    this.ondeT=max(0,this.ondeT-dt);if((actif&&appuyeA('KeyF')||this.bot?.onde)&&this.ondeT<=0&&!this.onde&&K.rg>0){this.onde=.001;G_SON?.j('onde',1.1)}
    if(this.onde){const o=this.onde;this.onde+=dt;if(o<.20&&this.onde>=.20){this.ondeT=K.onde;const R=11;G_ESSAIM.zone(p.x,p.y+.6,p.z,R,46,{pousse:30,haut:11,brule:false,sonne:1.6,genre:'souffle'});for(let i=0;i<34;i++){const a=i/34*TAU;G_FX.p(FUMEE,p.x+cos(a)*1.4,p.y+.4,p.z+sin(a)*1.4,cos(a)*hasard(15,24),hasard(.4,2),sin(a)*hasard(15,24),hasard(.7,1.3),.5,3.2,.40,.35,.29,.6,2.4,0,0,1)}for(const q of [1,.8])G_FX.p(ONDE,p.x,p.y+.2,p.z,0,0,0,.42*q,.6,R*1.5*q,.7,1.3,2.4,1);G_FX.p(ECLAT,p.x,p.y+.5,p.z,0,0,0,.14,2,6,.5,1.1,2.4,1);G_FX.lumiere(p.x,p.y+3.2,p.z,210,.55,.8,1,34,7);G_FX.sec=max(G_FX.sec,.8);this.secouer(.8);if(!lisseSous(p))G_TERRAIN.creuser(p.x,p.z,2.6,.35);G_CADAVRES.souffler(p.x,p.z,R*.8,.8);G_DEBRIS.souffler(p.x,p.y,p.z,R*.8,8)}if(this.onde>.62)this.onde=0}
  }
  // Premier obstacle plus haut que la taille, dont on peut atteindre le dessus
  chercherRebord(ax,az){const p=this.p,h=hypot(ax,az)||1;ax/=h;az/=h;for(let q=.35;q<1.35;q+=.12){const x=p.x+ax*q,z=p.z+az*q,k=icm(x,z);if(!LISSE[k])continue;const y=HS[k]-HC[k],d=y-p.y;if(d<.75)continue;if(d>2.75)return;const k2=icm(x+ax*.45,z+az*.45);if(HS[k2]-HC[k2]>y+.6)continue;let L=.34,yl=y;for(let s=.45;s<1.8;s+=.15){const c=icm(x+ax*s,z+az*s),g=HS[c]-HC[c];if(!LISSE[c])break;if(g<y-.5&&g>y-1.9){L=s+.42;yl=g;break}}
    // Derriere un parapet, il passe les jambes par-dessus et retombe sur la plate-forme
    this.rebord={x,z,y,L,yl,ax,az,t:0,d:.34+.10*d+(L>.5?.16:0),x0:p.x,y0:p.y,z0:p.z,s:0};this.v.set(0,0,0);this.montee=null;this.gaz=min(this.gaz,.25);G_SON?.j(SONS.rebord?'rebord':'pas_beton',1);this.secouer(.12);G_FX.p(FUMEE,x,y,z,autour0(1),1,autour0(1),.6,.2,.9,.5,.47,.42,.4,1.5);return}}
  // Les deux mains sur l'arete, les bras tirent, un genou passe, il se releve
  hisser(dt){const r=this.rebord,p=this.p;r.t+=dt/r.d;const u=min(1,r.t),h=doux(min(1,u/.62)),a=doux(max(0,(u-.34)/.58)),X=r.x-r.ax*.52,Z=r.z-r.az*.52;p.y=mix(r.y0,r.y+.03,h);if(r.yl<r.y&&a>.55)p.y=mix(r.y+.03,r.yl,doux((a-.55)/.45));p.x=mix(mix(r.x0,X,min(1,u/.2)),r.x+r.ax*r.L,a);p.z=mix(mix(r.z0,Z,min(1,u/.2)),r.z+r.az*r.L,a);if(u>.3&&!r.s){r.s=1;G_SON?.j(SONS.hisse?'hisse':'armure',.9)}this.sol=false;this.air=0;if(u>=1){this.rebord=null;p.y=max(G_FORT.contact(p,.2,1.2,.5),r.yl);this.sol=true;this.v.set(r.ax*2.4,0,r.az*2.4);this.bonds=min(this.K.bonds,max(1,this.bonds));G_SON?.j('pas_beton',.8)}}
  // Une patte de geant s'abat : tout ce qui est dessous disparait
  ecraser(x,z){const y=sol(x,z),d=hypot(x-this.p.x,z-this.p.z);G_FX.sec=1.4;G_SISMIQUE=1;this.secouer(1.2);G_FX.poussiere(x,y,z,24,90,5);if(dedans(x,z)){G_TERRAIN.creuser(x,z,9,2.4);G_FORT.zone(x,y+2,z,9,900);G_ESSAIM.zone(x,y+1,z,15,4000,{brule:false,pousse:40,haut:12})}G_SON?.a('chute_corps',x,y,z,3,.6);if(d<11&&!this.mort&&!this.dieu&&!G_P?.gagne){if(this.pilote)this.descendre(true);this.pilote=null;this.intouchable=0;this.vie=0;this.p.y=y;this.mourir('ecrase');for(const n of ['bras1_g','bras2_g','main_g','cuisse_d','tibia_d','pied_d'])this.pose.e[this.pose.i(n)]=0;this.debris(30);if(G_P)G_P.ecrase=1;apres(1.6,()=>G_HUD?.radio('ecrase'))}}
  ecraserSol(w){const p=this.p;G_ESSAIM.zone(p.x,p.y+.4,p.z,min(5.5,1.5+w*.17),w*2.6,{pousse:16,haut:6,brule:false,sonne:.7});G_FX.p(ONDE,p.x,p.y+.2,p.z,0,0,0,.3,.5,w*.35,.9,.8,.6,.6)}
  // ---------- La vue : tout pres de l'epaule ; elle tremble avec le monde
  camera(dt){
    if(this.pilote&&!this.mort){this.cameraPilote(dt);return}const c=G_R.cam,z=this.zoom,S=G_ARMES.a?.s,KC=this.K.cam,EC=this.ech,t=lim(this.tangage+(this.recY||0),-1.35,1.35),la=this.lacet+(this.recX||0),ct=cos(t),d=this.camDir.set(sin(la)*ct,sin(t),cos(la)*ct),r=T1.set(-cos(la),0,sin(la)),p=this.p;const lu=S?.lunette&&z>.55?doux((z-.55)/.4):0;this.lunette=this.saisi||this.mort?0:lu;let cible=mix(62+(this.sprint?6:0)+(this.gaz>.2?5:0)+(this.enVol?4:0)+(this.elanT>0?6:0),(S?.loupe||40)/(lu>0?this.gros||1:1),z);if(!this.vise)this.gros=1;
    if(this.saisi||this.mort&&this.bourreau){ // Vue de cote, collee au corps qu'on secoue
      const B=this.saisi||this.bourreau;this.camM=min(1,(this.camM||0)+dt*3.2);const u=doux(this.camM),an=B.cap+this.cote*(this.mort?1.15+.28*sin(this.mort*.5):1.35),o=T2.copy(this.pts.taille_prise).applyQuaternion(this.q).add(p),g=T3.set(fX[B.i],fY[B.i]+1.6,fZ[B.i]).lerp(o,.62);
      const di=this.mort?4.4+.35*this.mort:3.7,q=T4.set(sin(an)*di,.55+(this.mort?.8:.25),cos(an)*di),L=q.length();q.divideScalar(L);const lb=min(L,G_FORT.rayon(o,q,L+.3)-.3,rayonSol(o,q,L+1)-.3);const w=o.addScaledVector(q,max(1.4,lb));w.y=max(w.y,sol(w.x,w.z)+.35);if(this.camM<.05)this.camDep=c.position.clone();c.position.copy(this.camDep||w).lerp(w,u);
      this.viseC=(this.viseC||g.clone());if(this.camM<.05)this.viseC.copy(c.position).addScaledVector(this.camDirA||d,5);this.viseC.lerp(g,vers(this.camM<1?9:14,dt));this.camPos.copy(c.position);this.trembler(c,dt);c.lookAt(this.viseC);cible=this.mort?50:54;
    }else if(this.mort){const u=doux(this.mort/2),o=T2.copy(p);o.y+=1.1;c.position.lerp(T3.copy(o).addScaledVector(d.setY(0).normalize(),-3.6-u).add(T4.set(0,1.2+u,0)),vers(3,dt));c.position.y=max(c.position.y,sol(c.position.x,c.position.z)+.4);this.camPos.copy(c.position);this.trembler(c,dt);c.lookAt(o)}
    else{
      const run=this.sprintT>.2?1:0;this.runC=(this.runC||0)+(run-(this.runC||0))*vers(5,dt);const o=T2.copy(p);o.y+=1.86*EC-.22*this.bas-.10*this.runC;this.oy=this.oy===undefined||abs(this.oy-o.y)>1.5?o.y:this.oy+(o.y-this.oy)*vers(this.sol?16:40,dt);o.y=this.oy;
      const b=T3.copy(o).addScaledVector(r,mix(CAMR.d,CAMR.dv,z)*KC[0]).addScaledVector(d,-mix(CAMR.r+.55*this.runC,CAMR.rv,z)*KC[1]);b.y+=mix(CAMR.h,CAMR.hv,z)*KC[2];const e=T4.copy(b).sub(o),L=e.length();e.divideScalar(L);const q=min(L,G_FORT.rayon(o,e,L+.35)-.28,rayonSol(o,e,L+1)-.3);this.camD+=(q-this.camD)*(q<this.camD?1:vers(6,dt));c.position.copy(o).addScaledVector(e,max(.25,this.camD));const g=sol(c.position.x,c.position.z)+.25;if(c.position.y<g)c.position.y=g;if(this.lunette>0){T4.copy(o).addScaledVector(r,.16);T4.y+=.06;c.position.lerp(T4,this.lunette)}this.camPos.copy(c.position);this.cache=this.camD<.7||this.lunette>.5;
      // Pas lourds : la vue s'enfonce a chaque appui
      const bo=this.vit*mix(.018,.055,this.runC)*(1-z*.7);c.position.y-=abs(sin(this.ph*TAU))*bo;c.position.addScaledVector(r,sin(this.ph*TAU)*bo*.7);this.trembler(c,dt);c.lookAt(T5.copy(c.position).add(d));
      this.viserPoint(d);
    }
    this.camDirA=(this.camDirA||new V3()).copy(d);if(abs(this.fov-cible)>.01)this.fov+=(cible-this.fov)*vers(13,dt);const fo=this.fov+this.kick*1.3;if(abs(c.fov-fo)>.01){c.fov=fo;c.updateProjectionMatrix()}c.updateMatrixWorld();
    // Lampe d'epaule, la nuit
    const nu=U.nuit.value,L=this.lampe;L.intensity=nu>.25&&!this.mort?21*nu:0;const h=T6.copy(p).addScaledVector(r,.35).setY(p.y+2.05);L.position.copy(h).addScaledVector(d,.35);L.target.position.copy(this.camPos).addScaledVector(d,40);L.target.updateMatrixWorld();const V=G_R.vo.u;V.phP.value.set(L.position.x,L.position.y,L.position.z,L.intensity>0?.75*nu:0);T7.copy(L.target.position).sub(L.position).normalize();V.phD.value.set(T7.x,T7.y,T7.z,.955);V.phC.value.setRGB(1,.92,.80);
  }
  trembler(c,dt){const s=max(this.secoue,min(1.2,G_FX.sec)),k=s*s,n=this.tr=(this.tr||0)+dt*(22+8*s),f=G_P?.reg.secousse??1;c.position.x+=gn(n,1.5)*k*.22*f;c.position.y+=gn(n,7.5)*k*.22*f;c.position.z+=gn(n,13.5)*k*.22*f;const b=G_SISMIQUE*.028*f;c.position.y+=gn(n*1.7,21)*b;c.position.x+=gn(n*1.6,31)*b;c.up.set(gn(n,19.5)*k*.11*f+(this.recX||0)*.6,1,gn(n,25.5)*k*.05*f)}
  viserPoint(d){const D=this.camD+.5,o=T6.copy(this.camPos).addScaledVector(d,D);const mx=this.lunette>0?1500:900;let L=min(rayonSol(o,d,mx),G_FORT.rayon(o,d,mx));const h=G_ESSAIM.ligne(o,d,min(L,mx),.06,1);if(h.length)L=min(L,h[0][0]);this.portee=L;this.vif=h.length&&h[0][0]<=L+.01;this.point.copy(o).addScaledVector(d,max(L,1.2))}
  // ---------- Le corps
  animer(dt){
    const P=this.pose.repos(),o=P.o,p=this.p,v=this.v,a=G_ARMES.a,f=a?.f||'fusil',EC=this.ech,DB=this.cl==='f'?1:0,SY=(1-DB)*(1-.8*(this.solo||0)),D=!DB&&f==='rotatif',z=this.zoom,t=this.tangage,TP=U.temps.value;
    if(this.saisi||this.mort){this.animerPantin(dt,P);return}
    const c=cos(this.lacet),s=sin(this.lacet),lx=v.x*c-v.z*s,lz=v.x*s+v.z*c,vit=hypot(lx,lz),mv=this.sol?min(1,vit/2):0;this.vit+=(mv-this.vit)*vers(10,dt);let an=vit>.4?atan2(lx,lz):0,re=1;if(abs(an)>1.8){an=angle(an+PI);re=-1}this.an+=angle(an-this.an)*vers(8,dt);
    const run=doux((vit-4.5)/6)*(DB?.35:1),pas=mix(1.95,4.3,run)*EC;this.ph+=re*vit*dt/pas;const ph=this.ph,w=this.vit,app=mix(.62,.40,run),amp=pas*app*.5;
    if(this.sol&&w>.3){const u=floor(ph*2+.15);if(u!==this.pied){this.pied=u;this.pasSon(run)}}
    this.airA+=((this.sol?0:1)-this.airA)*vers(9,dt);const A=this.airA,ch=min(1,max(0,this.sprintT-.3)*3)*(this.charge?1:.7),on=this.onde?sin(PI*lim(this.onde/.62,0,1)):0,frappe=this.onde>.12?doux((this.onde-.12)/.08)*(1-doux((this.onde-.34)/.28)):0,so=this.sonne>0?min(1,this.sonne*3):0,g=this.gren;
    // En vol, la Crecerelle tient son arme d'une main : le buste reste droit et les ailes s'ouvrent de part et d'autre
    const SO=this.solo=(this.solo||0)+((this.cl==='v'&&!this.sol&&!this.panne&&!(g>0)?1:0)-(this.solo||0))*vers(7,dt);
    const tw=this.tw=(this.tw||0)+((DB?0:(tenue(f).tw??.8)*(1-.92*SO))*(a&&a.r>0&&(D||f==='roquette'||f==='flamme')?.25:1)-(this.tw||0))*vers(9,dt);const bob=-.045-.05*run*w-.032*w*cos(ph*TAU*2)-.03*z-.30*this.bas-.34*frappe-.35*so,yaw=lim(this.an,-1.0,1.0)*w,roul=sin(ph*TAU)*.055*w;
    const rb=this.rebord,ru=rb?min(1,rb.t):0,rk=rb?sin(PI*min(1,ru*1.15)):0,sT=this.sautT,s2=this.saut===2,B=(a,b,c,d)=>doux((sT-a)/b)*(1-doux((sT-c)/d)),pous=A*(s2?B(.13,.12,.42,.35):B(0,.05,.14,.16)),grp=A*(s2?B(0,.07,.13,.12):B(.20,.18,.44,.30)),chu=A*(v.y<-2?doux(-v.y/9):0),av_=lim(lz*.07,-1,1),co_=lim(lx*.07,-1,1);
    P.d[0].set(sin(ph*TAU)*.02*w,bob-.10*grp+.05*pous,-.03*run*w-.10*rk);const VA=this.volA=(this.volA||0)+((this.cl==='v'&&!this.sol&&!this.panne?this.enVol?1:.45:0)-(this.volA||0))*vers(5,dt),PV=VA*lim(lz*.045,-.35,.62),RV=VA*lim(lx*.035,-.45,.45);P.tourne('bassin',PV+.12*run*w*re+.16*ch+(.10+lim(lz*.02,-.2,.35))*A*(1-VA)+.35*frappe+(s2?.62:.16)*pous*av_-.34*grp-.12*chu+.42*rk,yaw-.10*(1-w)*SY-.22*tw,roul-RV-lim(lx*.02,-.25,.25)*A*(1-VA)-(s2?.55:.12)*pous*co_-(s2?.30:0)*grp*(co_||.4));P.tourne('taille',-t*.20-PV*.4+.08*run*w+.06+.18*frappe-(s2?.30:.10)*pous*av_+.42*grp+.10*rk,-yaw*.5-.06*SY-.20*tw,-roul*.8);P.tourne('torse',-t*.28-PV*.35+.05+.14*ch+.24*frappe+.2*so-(s2?.26:.06)*pous*av_+.22*grp-.10*rk+sin(TP*1.7)*.012,-yaw*.5-.26*SY-.30*tw+.06*z+.42*ch*SY-.5*sin(PI*g),-roul*.5);
    P.tourne('tete',-t*.44-PV*.3-.22*run*w*.5-.12*ch-.3*frappe,.34*SY+.68*tw-.06*z-.40*ch*SY,-.06*z+.015*sin(TP*1.1));P.tourne('epaule_g',0,0,-.10*z);P.tourne('epaule_d',0,0,.10*z);const vb=this.gaz*.04*sin(TP*80),nx=lim(lz*.04,-.5,.6)*A-.5*this.gaz;{const AO=this.ailes=(this.ailes||0)+((this.cl==='v'?this.panne?.05:this.enVol?.84:this.sol?.10:.66:.12*A)-(this.ailes||0))*vers(this.panne?3:9,dt);P.tourne('nacelle_g',nx*(1-VA)+vb+.30*VA-PV*.3,0,AO);P.tourne('nacelle_d',nx*(1-VA)-vb+.30*VA-PV*.3,0,-AO)}P.calcul();
    // Jambes : chaque pied se pose sur ce qu'il y a vraiment dessous
    for(const [h,q,de] of [['_g',1,0],['_d',-1,.5]]){
      const ip=o.i['pied'+h],R=o.p[ip];let u=(ph+de)%1;if(u<0)u+=1;let zz,hh,le;if(u<app){zz=mix(amp,-amp,u/app)/EC;hh=0;le=0}else{const k=(u-app)/(1-app),e=k*k*(3-2*k);zz=mix(-amp,amp,e)/EC;hh=sin(PI*k)*(.12+.34*run);le=sin(PI*k)}zz*=w;hh*=w;le*=w;
      const lat=q*(.17+.05*(1-w)+.10*frappe),re0=(q>0?.17:-.15)*(1-w)*(1+.6*frappe)+q*.03;let x=lat+sin(yaw)*zz,Z=cos(yaw)*zz+re0;const X=p.x+(x*c+Z*s)*EC,Y=p.z+(Z*c-x*s)*EC;let y=R.y+hh;if(this.sol){const g=(praticable(X,Y)-p.y)/EC;y+=(abs(g)<.62?g:0)*(1-le*.4)}
      if(A>.02){// Groupe : genoux a la poitrine. Poussee : jambes tendues derriere, l'une plus que l'autre. Chute : les pieds cherchent le sol
        const xa=q*(.17+.05*grp),ya=(q>0?.44:.26)+(q>0?.42:.34)*grp-(q>0?.22:.16)*pous-(q>0?.26:.10)*chu,za=(q>0?.20:-.24)+(q>0?.22:.34)*grp-(q>0?.62:.40)*pous*(av_>=-.2?1:-.7)+(q>0?-.04:.22)*chu;x=mix(x,xa-co_*.22*pous,A);Z=mix(Z,za,A);y=mix(y,ya,A);if(VA>.01){x=mix(x,q*.15,VA);Z=mix(Z,(q>0?-.10:-.30)-.42*lim(lz*.08,-.6,1)*VA,VA);y=mix(y,(q>0?.26:.16)+.14*lim(lz*.08,0,1)+.03*sin(TP*2.1+q),VA)}}
      if(rb){const g=doux((ru-(q>0?.28:.56))/.30),arc=sin(PI*g);x=q*(.17+.05*arc);y=R.y-.12*(1-g)*rk+arc*(q>0?.52:.26);Z=mix(-.20,.12,g)+arc*(q>0?.34:.12)}
      P.ik('cuisse'+h,'tibia'+h,R,T2.set(x,y,Z).clone(),T3.set(sin(yaw)*.6+q*.16,.1,cos(yaw)).clone());
      P.suit('pied'+h,QA.setFromEuler(EUL.set(le*.6*(u>app&&u<app+.3?1:-.3)+A*(.30+.75*pous-.45*grp-.25*chu)+(rb?.5*rk:0),yaw+q*.14,0,'YXZ')));
    }
    // L'arme : hanche ou epaule, balancement, recul, rechargement
    const main=(h,pt,qh,po)=>{const i=o.i['main'+h],poi=T5.copy(this.pts['poing'+h]).sub(o.p[i]).applyQuaternion(qh);return P.ik('bras1'+h,'bras2'+h,o.p[i],T6.copy(pt).sub(poi).clone(),po||T7.set(h==='_g'?.62:-.18,-1,h==='_g'?-.05:-.42).clone())};
    if(DB){this.deuxBras(dt,P,o,main,bob,ph,w,A,frappe,so);this.q.setFromAxisAngle(HAUT,this.lacet);this.reacteurs(dt,P,o);return}
    const te=tenue(f),of=this.off.lerp(T1.set(mix(te.h[0],te.v[0],z)-.03*SO,mix(te.h[1],te.v[1],z)-.10*SO,mix(te.h[2],te.v[2],z)+.08*SO),vers(15,dt)),G=T4.copy(of),ra=a&&a.r>0?1-a.r/a.rT:0,rc=ra>0?sin(PI*lim(ra,0,1))**.5*(1-SO):0,chg=G_ARMES.ch>0?sin(PI*min(1,G_ARMES.ch/.42)):0,kk=this.kick;
    // Lance-roquettes, lance-flammes et canon rotatif se rechargent devant le torse, culasse tournee vers la main gauche
    const RT={rotatif:[.95,1.28],roquette:[1.15,1.34],flamme:[.8,1.42],essaim:[.7,1.40]}[f],rp=ra>0&&RT?doux(min(1,ra/.15,(1-ra)/.15)):0,yr=RT?-rp*RT[0]:0;
    const cour=min(1,this.sprintT*4)*(1-z),ql=QC.setFromEuler(EUL.set(-t*.94+.55*cour*(D?.3:1)+chg*1.0+rc*.10-kk*.045*(D?.4:1)+.9*frappe+.4*so-.25*sin(PI*g),(D?.1:.62)*cour-sin(ph*TAU)*.03*w+.10*rc*(1-rp)+yr,-.12*cour+rc*.52*(1-rp)+sin(ph*TAU)*.02*w,'YXZ')).clone();
    G.sub(PIV).applyQuaternion(QB.setFromEuler(EUL.set(-t*.55,0,0))).add(PIV);G.y+=bob*.85-sin(ph*TAU*2)*.014*w-.05*rc-.22*cour*(D?.2:.6)-chg*.18-.42*frappe;G.x+=sin(ph*TAU)*.016*w+.10*cour*(D?0:1)-.10*frappe;G.z-=kk*.085*(D?.35:1)+.06*cour;if(rp>0)G.lerp(T1.set(-.20,RT[1],.30),rp);
    const pg=M[modA(f)].points,qd=QMD;
    const qhd=ql.clone().multiply(qd);main('_d',G,qhd);P.suit('main_d',qhd);
    let qg=te.g==='libre'?new T.Quaternion().setFromEuler(EUL.set(-.2,.1,.12)):ql.clone().multiply(te.g==='haute'?QMH:te.g==='poignee'?QMD:te.g==='deux'?QM2:QMG),gp=te.g==='libre'?T3.set(.50,1.05+.02*sin(TP*1.7)+.03*w*sin(ph*TAU*2),.16+.22*w*sin(ph*TAU)):T3.copy(pg.main_g||T1.set(0,.03,.4)).applyQuaternion(ql).add(G);if(te.g==='libre'&&this.gestuelle>0){this.gestuelle-=dt;const u=sin(PI*min(1,this.gestuelle/.9));gp.lerp(T1.set(.34,2.28,.62),u)}
    if(SO>.01){gp=gp.clone().lerp(T1.set(.62,1.16+.03*sin(TP*2.3),-.16-.30*max(0,PV)),SO);qg=qg.clone().slerp(QD.setFromEuler(EUL.set(.30,.15,.60)),SO)}
    if(rc>.02&&!g&&te.g!=='libre'){ // la main va au chargeur, descend a la ceinture, remonte
      const c0=T1.copy(pg.chargeur||gp).applyQuaternion(ql).add(G),ce=T2.set(.30,1.12,.10),k=ra;gp=gp.clone();const m1=doux(k/.18),m2=doux((k-.24)/.2),m3=doux((k-.48)/.2),m4=doux((k-.82)/.16);gp.lerp(c0,m1).lerp(ce,m2).lerp(c0,m3).lerp(T7.copy(pg.main_g||c0).applyQuaternion(ql).add(G),m4)}
    if(g>0){const u=1-g,b=u<.35?doux(u/.35):1,l=u>.35?doux((u-.35)/.25):0,A1=T1.set(.62,2.05,-.38),A2=T2.set(.30,1.95,.85);gp=gp.clone().lerp(A1,b).lerp(A2,l).lerp(T7.copy(pg.main_g||A2).applyQuaternion(ql).add(G),doux((u-.72)/.28));qg=ql.clone()}
    if(frappe>.01||on>.3&&this.onde<.2){const h=this.onde<.12?doux(this.onde/.12):1-doux((this.onde-.12)/.08);gp=gp.clone().lerp(T1.set(.34,mix(.62,2.35,h),.52),max(frappe,doux(this.onde/.1)*(1-doux((this.onde-.4)/.2))))}
    if(ch>.1&&!g){gp=gp.clone().lerp(T1.set(.12,1.62,.48),.9*ch)}
    // Sur un rebord, les deux mains sont a plat sur l'arete ; l'arme suit la droite
    if(rb){const m=doux(ru/.12)*(1-doux((ru-.50)/.24)),c1=cos(this.lacet),s1=sin(this.lacet),X=rb.x-p.x,Z=rb.z-p.z,fx=X*c1-Z*s1,fz=X*s1+Z*c1,ex=rb.ax*c1-rb.az*s1,ez=rb.ax*s1+rb.az*c1,y=rb.y-p.y+.10,mg=T1.set(fx+ez*.30+ex*.06,y,fz-ex*.30+ez*.06);gp=gp.clone().lerp(mg,m);qg=qg.clone().slerp(QD.setFromEuler(EUL.set(-.15,atan2(ex,ez),0,'YXZ')),m);const md=T2.set(fx-ez*.32,y+.10,fz+ex*.32);G.lerp(md,m*.85);main('_d',G,qhd);P.suit('main_d',qhd)}
    // Les bras s'ouvrent dans le second bond
    else if(s2&&pous>.05&&!g&&rc<.02&&!this.tir&&z<.2){gp=gp.clone().lerp(T1.set(.62,1.50,-.10),.55*pous)}
    this.cibG=gp;main('_g',gp,qg);P.suit('main_g',qg);for(const h of ['_g','_d'])P.q[o.i['epaule'+h]].copy(P.q[o.i.torse]).slerp(P.q[o.i['bras1'+h]],.30);
    P.ecrire();this.q.setFromAxisAngle(HAUT,this.lacet);this.qArme.copy(this.q).multiply(ql);this.pArme.copy(G).multiplyScalar(EC).applyQuaternion(this.q).add(p);this.tete.copy(p).setY(p.y+2.05*EC);
    this.bouche.copy(pg.bouche||T1.set(0,0,1)).multiplyScalar(EC).applyQuaternion(this.qArme).add(this.pArme);this.dirTir.copy(this.point).sub(this.bouche);if(this.dirTir.length()<1.6||this.dirTir.dot(this.camDir)<0)this.dirTir.copy(this.camDir);this.dirTir.normalize();this.reacteurs(dt,P,o);
  }
  pasSon(run){
    const p=this.p,b=lisseSous(p),k=icm(p.x,p.z),ch=SOLD[k*4+1]>110||G_CADAVRES.cases.get(G_CADAVRES.cle(p.x,p.z))?.length>1,n=b?'pas_beton':ch?SONS.pas_cadavre?'pas_cadavre':'pas_carapace':'pas_terre';G_SON?.j(n,.42+.3*run,hasard(.92,1.06));if(random()<.7)G_SON?.j('armure',.22+.16*run,hasard(.9,1.1));this.secouer(.05+.10*run);
    if(!b){G_FX.p(FUMEE,p.x,p.y+.05,p.z,-this.v.x*.1,.7,-this.v.z*.1,.8,.15,.75,.36,.30,.24,.35,2);G_TERRAIN.marques.poser(p.x,p.z,.45,0,0,0,.05)}if(ch&&!b)G_FX.p(GOUTTE,p.x,p.y+.1,p.z,autour0(2),hasard(1,3),autour0(2),.5,.06,.02,.30,.33,.045,1,.3,20,.03);
  }
  // Pris dans les mandibules : bras et jambes battent, la tete ballotte
  animerPantin(dt,P){
    const o=P.o,S=this.saisi||this.bourreau,t=(S?.t||0),w=(S?.w||0)*1.0,B=this.ac,f=S?1:0,k=this.mort&&!S?doux(this.mort/.7):0,po=this.saisi?.po>0?1:0,vi=this.mort?max(.25,1-this.mort*.22):1,TP=U.temps.value,am=lim(B.length()*.05,0,1.1);
    if(k){P.d[0].set(0,-.62*k,0);P.tourne('bassin',.25*k,0,.12*k);P.tourne('torse',.5*k,0,.1);P.tourne('tete',.45*k,.3*k,0);for(const [h,q] of [['_g',1],['_d',-1]]){P.tourne('cuisse'+h,-1.15*k,0,q*.15);P.tourne('tibia'+h,2.05*k);P.tourne('bras1'+h,-.25*k,0,q*.15);P.tourne('bras2'+h,-.5*k)}}
    else{const L=lim(B.x*.04,-1,1),Z=lim(B.z*.04,-1,1);P.tourne('taille',.15*sin(w*.9)+.1,.2*sin(w*.6),.2*L);P.tourne('torse',.18*sin(w)+Z*.3,.35*sin(w*.7),.25*L);P.tourne('tete',.35*sin(w*1.1+.6)*am+.1,.5*sin(w*.8)*am,.3*L);
      for(const [h,q,d] of [['_g',1,0],['_d',-1,1.7]]){P.tourne('cuisse'+h,(-.45+.75*sin(w*.8+d))*vi,0,q*(.22+.3*am)+L*.4);P.tourne('tibia'+h,(.75+.6*sin(w*.9+d+1))*vi);P.tourne('pied'+h,.4);P.tourne('bras1'+h,(-1.0+.9*sin(w*.7+d))*vi,q*.2,q*(.7+.5*sin(w*.6+d)));P.tourne('bras2'+h,(-.8+.5*sin(w*1.2+d))*vi)}
      // Coups de poignard dans la tete de la bete
      if(po){const u=(this.saisi.k%2?1:0)+max(0,this.saisi.stab)/.23,c=sin(PI*min(1,max(0,this.saisi.stab)/.23));P.tourne('bras1_g',-2.5+1.35*(1-c),.1,.35);P.tourne('bras2_g',-1.2+.9*(1-c))}
      else if(this.saisi)P.tourne('bras1_g',-1.35+.25*sin(w*2.2),-.2,.1);if(this.saisi){P.tourne('bras1_d',-1.35+.12*sin(w),.1,-.12);P.tourne('bras2_d',-.35)}}
    P.calcul().ecrire();const i=o.i.main_d,qh=QA.copy(P.q[i]).multiply(QB.copy(QMD).invert());this.qArme.copy(this.q).multiply(qh);P.point('main_d',this.pts.poing_d,this.pArme).applyQuaternion(this.q).add(this.p);if(this.saisi){const c=this.tetePrise(this.saisi);this.dirTir.copy(c).sub(this.pArme).normalize();this.point.copy(c);this.qArme.setFromUnitVectors(AXZ,this.dirTir)}
    const f0=G_ARMES.a?.f||'fusil';for(const m of this.mains){m.pArme.copy(this.pArme);m.qArme.copy(this.qArme);m.bouche.copy(this.pArme).addScaledVector(this.dirTir,1);m.dirTir.copy(this.dirTir)}this.bouche.copy(M[modA(f0)].points.bouche||T1.set(0,0,1)).applyQuaternion(this.qArme).add(this.pArme);this.gaz=0;
    if(this.couteau){this.couteau.debut();if(po){const m=P.i('main_g');QB.copy(this.q).multiply(P.q[m]).multiply(QC.setFromAxisAngle(AXX,PI));const q=P.point('main_g',this.pts.poing_g,T1).applyQuaternion(this.q).add(this.p);this.couteau.ajoute(q.x,q.y,q.z,1,QB.x,QB.y,QB.z,QB.w,16777215,0,.5,-1,0,0,0,1)}this.couteau.fin()}
  }
  reacteurs(dt,P,o){
    if(this.couteau){this.couteau.debut();this.couteau.fin()}const gz=this.gaz;if(gz<.08)return;this.jA=(this.jA||0)%1+min(3,dt*60);const n=floor(this.jA);for(const h of ['_g','_d']){const i=o.i['nacelle'+h],b=T1.copy(this.pts['tuyere'+h]).sub(o.p[i]).applyQuaternion(P.q[i]).add(P.p[i]).multiplyScalar(this.ech).applyQuaternion(this.q).add(this.p),d=T2.set(0,-1,-.25).applyQuaternion(P.q[i]).applyQuaternion(this.q).normalize();
      for(let k=0;k<n;k++){const e=k*.2+random()*.15;G_FX.p(FEU,b.x+d.x*e,b.y+d.y*e,b.z+d.z*e,this.v.x+d.x*13,this.v.y+d.y*13,this.v.z+d.z*13,this.cl==='v'?.075:.12,.10,this.cl==='v'?.20:.26,.30,.75,1.7,gz,1)}if(n&&random()<(this.cl==='v'?.16:.7))G_FX.p(FUMEE,b.x+d.x*.8,b.y+d.y*.8,b.z+d.z*.8,d.x*6+autour0(1),d.y*6,d.z*6+autour0(1),hasard(.7,1.5),.2,1.3,.50,.50,.52,.35,1.8);G_FX.p(HALO,b.x,b.y,b.z,this.v.x,this.v.y,this.v.z,.05,.5,.3,.2,.5,1.1,gz)}
  }
  dessiner(){
    for(const l of this.lots)l.debut();const p=this.p,l=this.lots[0];if(!this.pilote&&(!this.cache||this.saisi||this.mort))l.ajoute(p.x,p.y,p.z,this.ech,this.q,this.pose.ligne,this.vie*5/this.vieM,this.sucs,this.suie,min(1,this.gaz*1.4),this.flashSeg,.35+.65*U.nuit.value,0);for(const l of this.lots)l.fin();G_VEST?.dessiner(this);
  }
}
const lisseSous=p=>!!LISSE[icm(p.x,p.z)]&&p.y>sol(p.x,p.z)+.12;
const CAMR={d:1.16,dv:1.02,r:2.75,rv:1.45,h:.52,hv:.34};let G_SISMIQUE=0,G_HUD=null,G_P=null;
// Le temps du jeu : ralentis brefs aux moments forts
const G_TEMPS={v:1,c:1,t:0,ralentir(v,d){if(v<=this.c||this.t<.05){this.c=v;this.t=max(this.t,d)}},maj(dr){if(this.t>0){this.t-=dr;if(this.t<=0)this.c=1}this.v+=(this.c-this.v)*vers(this.c<this.v?30:7,dr);return this.v}};

// ===== 81-classes.js
// Ce qui est propre a chaque classe : le vol et la jauge de la Crecerelle, les propulseurs et les deux bras du Foreur, le marcheur du Convoyeur.
const PLAF_VOL=32; // hauteur de vol au-dessus du sol
Object.assign(Heros.prototype,{
  // ---------- La Crecerelle
  // La jauge remonte seule, plus vite au sol. En panne, elle remonte plus vite encore, mais plus rien ne marche avant qu'elle soit pleine
  energie(dt){this.enT=max(0,this.enT-dt);if(this.mort)return;const R=this.RE;if(this.panne){this.en+=36*R.panne*R.rec*dt;if(random()<dt*12)G_FX.p(ETINCELLE,this.p.x+autour0(.4),this.p.y+hasard(1,2),this.p.z+autour0(.4),autour0(3),hasard(0,3),autour0(3),.4,.03,.01,2.6,1.2,.5,1,1,12,.03);if(this.en>=this.enM){this.en=this.enM;this.panne=0;G_SON?.j(sonOu('panne_fin','grenade_prete'),1)}return}if(this.enT<=0&&!this.enVol)this.en=min(this.enM,this.en+(this.sol?25:11)*R.rec*dt)},
  voler(dt,actif,l,dx,dz){
    const p=this.p,v=this.v,b=this.bot,R=this.RE,plane=this.K.plane,veut=(actif&&appuye('Space')||b?.vole)&&this.sonne<=0&&!plane,tenu=(actif&&appuye('Space')||b?.vole)&&plane,ap=actif&&appuyeA('Space')||b?.saute;this.elanC=max(0,this.elanC-dt);this.elanT=max(0,this.elanT-dt);
    // Premier appui : elle decolle d'un coup
    if(ap&&this.sol&&!this.panne&&this.sonne<=0){v.y=plane?13.5:8.2;this.sol=false;this.air=.01;this.sautT=0;this.saut=1;this.gaz=1.1;G_SON?.j(sonOu('envol','reacteur'),.9,hasard(.95,1.05));G_FX.poussiere(p.x,p.y,p.z,2.6,10);this.depenser(1.5)}
    const h=p.y-sol(p.x,p.z);this.enVol=veut&&!this.sol&&!this.panne&&this.depenser(24*R.vol*dt)?1:0;
    if(this.enVol){const k=lim((PLAF_VOL-h)/8,0,1);v.y+=(GRAV*.62+(v.y<8.6*k?26:0))*dt;if(k<=0)v.y=min(v.y,0);this.gaz=1;G_SON?.boucle(sonOu('vol','reacteur_b'),.5)}
    // Panne en l'air : elle plane un peu, les ailes repliees, puis tombe
    if(this.panne&&!this.sol&&v.y<-15)v.y=-15;else if(tenu&&!this.sol&&v.y<-2.4){/* Ailes de toile : elle plane tant qu'on tient */v.y+=(-2.4-v.y)*vers(7,dt);if(l>.1){v.x+=(dx/l*12.5-v.x)*vers(1.6,dt);v.z+=(dz/l*12.5-v.z)*vers(1.6,dt)}}
    else if(!this.panne&&!this.sol&&!this.enVol&&v.y<-9.5)v.y+=(-9.5-v.y)*vers(4,dt);
    // Elan : droit devant, ou dans la direction demandee
    if((actif&&(appuyeA('ShiftLeft')||appuyeA('ShiftRight'))||b?.elan)&&this.elanC<=0&&this.sonne<=0&&this.K.rg>1){if(this.depenser(11*R.vol)){const n=l>.1?1/l:0,x=n?dx*n:sin(this.lacet),z=n?dz*n:cos(this.lacet);v.x=x*24;v.z=z*24;v.y=max(v.y,this.sol?3.6:2.2);this.sol=false;this.air=.01;this.elanT=.20;this.elanC=.34;this.gaz=1.3;this.saut=2;this.sautT=0;G_SON?.j(sonOu('elan','bond2'),1,hasard(.95,1.08));this.secouer(.16);G_FX.p(ONDE,p.x,p.y+1.2,p.z,0,0,0,.22,.4,2.6,.6,1.1,2.2,.8);for(let i=0;i<12;i++)G_FX.p(FUMEE,p.x+autour0(.5),p.y+hasard(.6,1.7),p.z+autour0(.5),-x*hasard(4,13)+autour0(2),autour0(1.5),-z*hasard(4,13)+autour0(2),hasard(.3,.7),.16,1.2,.55,.57,.62,.4,3)}else G_SON?.j('ui_refus',.6)}
    if(this.elanT>0&&this.sol===false&&this.elanT<=dt){v.x*=.62;v.z*=.62}
    if(this.sol||this.enVol||this.elanT>0)return;if(!this.panne&&v.y<-2)this.gaz=max(this.gaz,.28);
  },
  // ---------- Le Foreur : ses propulseurs viennent de ses armes
  // Nombre de poussees de chaque sorte avec la paire en main
  pou(k){const m=this.K[k];if(!m)return 0;let n=0;for(const s of G_ARMES.deux)if(s?.s.pou===k)n++;return n?n+m:0},
  propulser(dt,actif,l,dx,dz){
    const p=this.p,v=this.v,b=this.bot,nC=this.pou('cote'),nH=this.pou('haut');this.pousT=max(0,(this.pousT||0)-dt);this.pousC=max(0,(this.pousC||0)-dt);
    if(nC)this.pouC=min(this.pouC,nC);if(nH)this.pouH=min(this.pouH,nH);if(this.pouC<nC){this.pouCT+=dt;if(this.pouCT>1.35){this.pouCT=0;this.pouC++}}else this.pouCT=0;if(this.pouH<nH){this.pouHT+=dt*(this.sol?1:.4);if(this.pouHT>1.5){this.pouHT=0;this.pouH++}}else this.pouHT=0;
    if((actif&&(appuyeA('ShiftLeft')||appuyeA('ShiftRight'))||b?.elan)&&this.pousC<=0&&this.sonne<=0){if(nC&&this.pouC>0){this.pouC--;const n=l>.1?1/l:0,x=n?dx*n:sin(this.lacet),z=n?dz*n:cos(this.lacet);v.x=x*19.5;v.z=z*19.5;v.y=max(v.y,this.sol?2.6:3);this.sol=false;this.air=.01;this.pousT=.32;this.pousC=.30;this.gaz=1.3;G_SON?.j(sonOu('propulseur','reacteur'),1.1,hasard(.92,1.02));this.secouer(.30);G_FX.lumiere(p.x-x*1.5,p.y+1,p.z-z*1.5,140,1,.62,.28,18,7);for(let i=0;i<18;i++)G_FX.p(FUMEE,p.x+autour0(.7),p.y+hasard(.1,1.4),p.z+autour0(.7),-x*hasard(5,16)+autour0(3),hasard(.3,2),-z*hasard(5,16)+autour0(3),hasard(.6,1.3),.3,2.2,.50,.42,.33,.5,2.6)}else G_SON?.j('ui_refus',.6)}
    if((actif&&appuyeA('Space')||b?.saute)&&this.sonne<=0){if(nH&&this.pouH>0){this.pouH--;v.y=this.sol?13.5:12.5;if(l>.1){const w=max(hypot(v.x,v.z),9);v.x=dx/l*w;v.z=dz/l*w}this.sol=false;this.air=.01;this.sautT=0;this.saut=1;this.gaz=1.6;G_SON?.j(sonOu('propulseur','reacteur'),1.1,hasard(.80,.90));this.secouer(.34);G_FX.poussiere(p.x,p.y,p.z,4,16);G_FX.lumiere(p.x,p.y+.5,p.z,160,1,.62,.28,18,6)}else if(this.sol){v.y=6.4;this.sol=false;this.air=.01;this.sautT=0;this.saut=1;G_SON?.j('saut',1,.8);G_FX.poussiere(p.x,p.y,p.z,2.4,8)}else G_SON?.j('ui_refus',.5)}
    if(this.pousT>0&&this.pousT<=dt){v.x*=.45;v.z*=.45}
  },
  // Chaque bras porte son arme, independant de l'autre. Le buste reste droit
  deuxBras(dt,P,o,main,bob,ph,w,A,frappe,so){
    const EC=this.ech,p=this.p,t=lim(this.tangage+(this.recY||0)*.4,-1.2,1.1),chg=G_ARMES.ch>0?sin(PI*min(1,G_ARMES.ch/.5)):0,TP=U.temps.value;
    for(let k=0;k<2;k++){
      const s=G_ARMES.deux[k],q=k?-1:1,h=k?'_d':'_g',M_=this.mains[k],f=s?.f;let G=T4,R=EUL.set(0,0,0,'YXZ');const oc=q*sin(ph*TAU*1)*.03*w;
      if(!s){ // Bras nu : il pend et balance
        main(h,T1.set(q*.72,1.00,.12+q*.22*w*sin(ph*TAU)),new T.Quaternion().setFromEuler(EUL.set(-.25,0,q*.14,'YXZ')));P.suit('main'+h,new T.Quaternion().setFromEuler(EUL.set(-.25,0,q*.14,'YXZ')));M_.pArme.copy(p).setY(p.y+1.2);M_.bouche.copy(M_.pArme);M_.dirTir.copy(this.camDir);continue}
      const S=s.s,u=s.ap>0?min(1,s.ap/(S.charge||1)):0,cu=s.cul,ra=s.r>0?1-s.r/s.rT:0,rc=ra>0?sin(PI*ra)**.6:0,le=s.leve=s.leve||0;
      let x=q*.60,y=1.40,z=.50,rx=-t*.96,ry=-q*.035,rz=0;
      if(f==='pieu'){const pp=s.pp??1,av=pp<.16?pp/.16:pp<1?1-doux((pp-.16)/.84):0;z+=.34*av-.10*(1-av);y-=.05;}
      else if(f==='masse'){const im=s.imp=max(0,(s.imp||0)-dt*2.6);if(cu>.9)s.imp=1;y+=.74*doux(u)-.52*doux(im);z+=-.42*doux(u)+.42*doux(im);rx+=-1.25*doux(u)+.62*doux(im);x-=q*.16*(doux(u)+doux(im))}
      else if(f==='bouclier'){const L=doux(le);x=mix(q*.78,q*.22,L);y=mix(1.18,1.38,L);z=mix(.24,.74,L);ry=mix(q*.72,0,L);rx=mix(0,-t*.55,L)+(s.fond>0?.5*(1-L):0);rz=mix(q*.10,0,L)}
      else if(f==='rotatif'||f==='bruleur'){y=1.24;z=.40}
      else if(f==='mortier'){rx=-max(t,.15)*.9-.42;y=1.34}
      else if(f==='missiles'){y=1.78;x=q*.74;z=.18}
      z-=cu*(f==='canon'?.26:f==='mortier'?.20:.05)*(S.melee?0:1);rx-=cu*(f==='canon'?.20:f==='mortier'?.14:.015)*(S.melee?0:1);
      rx+=chg*.8+rc*.42+.5*frappe+.35*so;y+=bob*.8-.10*rc-chg*.2-.30*frappe-.03*A;ry+=q*.22*rc;x+=oc*.4;z+=oc;y+=.02*sin(ph*TAU*2)*w;
      G=new V3(x,y,z);const ql=new T.Quaternion().setFromEuler(EUL.set(rx,ry,rz,'YXZ')),qh=ql.clone().multiply(QMD);main(h,G,qh,new V3(q*.8,-1,-.34));P.suit('main'+h,qh);
      const pg=M[modA(f)].points;M_.qArme.setFromAxisAngle(HAUT,this.lacet).multiply(ql);M_.pArme.copy(G).multiplyScalar(EC).applyQuaternion(QA.setFromAxisAngle(HAUT,this.lacet)).add(p);M_.bouche.copy(pg.bouche||T1.set(0,0,1)).multiplyScalar(EC).applyQuaternion(M_.qArme).add(M_.pArme);
      M_.dirTir.copy(this.point).sub(M_.bouche);if(M_.dirTir.length()<2.2||M_.dirTir.dot(this.camDir)<0)M_.dirTir.copy(this.camDir);M_.dirTir.normalize()}
    for(const h of ['_g','_d'])P.q[o.i['epaule'+h]].copy(P.q[o.i.torse]).slerp(P.q[o.i['bras1'+h]],.30);P.ecrire();const m=this.mains[G_ARMES.deux[1]?1:0];this.pArme.copy(m.pArme);this.qArme.copy(m.qArme);this.bouche.copy(m.bouche);this.dirTir.copy(m.dirTir);this.tete.copy(p).setY(p.y+2.05*EC);
  },
  // Avant un tir, l'arsenal lit la bouche de la bonne main
  main_(k){const m=this.mains[k];this.bouche.copy(m.bouche);this.dirTir.copy(m.dirTir);this.pArme.copy(m.pArme);this.qArme.copy(m.qArme)},
  // ---------- Le Convoyeur dans son marcheur
  embarquer(r){if(this.pilote||this.mort||this.saisi)return;this.rebord=this.montee=null;this.monA=0;this.pilote=r;r.pil=1;r.dep=0;this.vitP=0;this.zoom=0;this.sol=true;this.v.set(0,0,0);this.lacet=r.cap+r.pan;this.camP=null;G_SON?.j(sonOu('marcheur_monte','hisse'),1);G_HUD?.dire(r.nom_||'Marcheur',1.4)},
  descendre(force){const r=this.pilote;if(!r)return;this.pilote=null;r.pil=0;r.x0=r.p.x;r.z0=r.p.z;r.cap0=r.cap;const a=r.cap+PI,d=force?1.5:3.6;this.p.set(r.p.x+sin(a)*d,r.p.y+(force?4.5:1.6),r.p.z+cos(a)*d);const y=praticable(this.p.x,this.p.z);if(this.p.y<y)this.p.y=y;this.v.set(sin(a)*(force?7:2),force?10:3,cos(a)*(force?7:2));this.sol=false;this.air=.01;this.intouchable=force?1.4:.5;this.camD=1;this.oy=undefined;if(force){this.secouer(1);this.deg=1}G_SON?.j(sonOu('marcheur_descend','saut'),1)},
  piloter(dt,actif){
    const r=this.pilote,b=this.bot,k=(...c)=>actif&&appuye(...c)?1:0;if(!r.a||r.pv<=0||r.mo){this.descendre(true);return}if(G_P.phase!=='vague'&&G_P.phase!=='choix'){this.descendre();return}
    let av=k('KeyW','ArrowUp')-k('KeyS','ArrowDown'),la=k('KeyD','ArrowRight')-k('KeyA','ArrowLeft');if(b){av=b.av||0;la=b.la||0}const l=hypot(av,la),fx=sin(this.lacet),fz=cos(this.lacet);r.cx=l>.05?(fx*av-fz*la)/max(1,l):0;r.cz=l>.05?(fz*av+fx*la)/max(1,l):0;r.vite=k('ShiftLeft','ShiftRight')||b?.court?1:0;
    r.but=(r.but||new V3()).copy(this.point);r.feu=this.tir?1:0;r.mis_=this.tir2?1:0;if(actif&&appuyeA('Space')||b?.saute)r.sauter_();
    this.p.copy(r.p);this.v.set(r.vx||0,0,r.vz||0);this.intouchable=.15;this.sol=true;this.vit=0;this.bas=0},
  cameraPilote(dt){
    const c=G_R.cam,r=this.pilote,t=lim(this.tangage+(this.recY||0),-1.2,1.2),la=this.lacet+(this.recX||0),ct=cos(t),d=this.camDir.set(sin(la)*ct,sin(t),cos(la)*ct),R=T1.set(-cos(la),0,sin(la)),o=T2.copy(r.p);o.y+=6.1;this.camP=(this.camP||o.clone()).lerp(o,vers(14,dt));o.copy(this.camP);const b=T3.copy(o).addScaledVector(R,2.5).addScaledVector(d,-8.2);b.y+=.9;const e=T4.copy(b).sub(o),L=e.length();e.divideScalar(L);const q=min(L,G_FORT.rayon(o,e,L+.4)-.4,rayonSol(o,e,L+1)-.4);this.camD+=(q-this.camD)*(q<this.camD?1:vers(5,dt));c.position.copy(o).addScaledVector(e,max(1.5,this.camD));const g=sol(c.position.x,c.position.z)+.4;if(c.position.y<g)c.position.y=g;this.camPos.copy(c.position);this.lunette=0;this.cache=true;this.trembler(c,dt);c.lookAt(T5.copy(c.position).add(d));this.viserPoint(d);this.bouche.copy(r.p).setY(r.p.y+5);this.dirTir.copy(this.camDir);
    const cible=62-(this.zoom||0)*20;if(abs(this.fov-cible)>.01)this.fov+=(cible-this.fov)*vers(10,dt);if(abs(c.fov-this.fov)>.01){c.fov=this.fov;c.updateProjectionMatrix()}c.updateMatrixWorld();this.camDirA=(this.camDirA||new V3()).copy(d);const nu=U.nuit.value,V=G_R.vo.u,P=this.lampe;P.intensity=nu>.25?30*nu:0;P.position.copy(r.p).setY(r.p.y+6).addScaledVector(d,1.6);P.target.position.copy(this.camPos).addScaledVector(d,50);P.target.updateMatrixWorld();V.phP.value.set(P.position.x,P.position.y,P.position.z,P.intensity>0?.8*nu:0);T7.copy(d);V.phD.value.set(T7.x,T7.y,T7.z,.955);V.phC.value.setRGB(1,.92,.80)},
});
// ---------- Le marcheur pilote : il obeit au regard. Deux bras : canon a gauche, missiles a droite
Object.assign(Robot.prototype,{
  sauter_(){if(this.vyS||this.sautC>0||this.ciel>0)return;this.vyS=13.5;this.sautC=4.5;G_SON?.a(sonOu('propulseur','reacteur'),this.p.x,this.p.y+2,this.p.z,1.6,.7);G_FX.poussiere(this.p.x,this.p.y,this.p.z,7,24);G_FX.sec=max(G_FX.sec,.5)},
  conduire(dt){
    const p=this.p,v=this.vite?9.4:6.2,e=vers(this.vyS?.8:3.2,dt);this.vx=(this.vx||0)+((this.cx||0)*v-(this.vx||0))*e;this.vz=(this.vz||0)+((this.cz||0)*v-(this.vz||0))*e;this.v=hypot(this.vx,this.vz);this.sautC=max(0,(this.sautC||0)-dt);p.x=lim(p.x+this.vx*dt,-235,235);p.z=lim(p.z+this.vz*dt,-235,235);const y=G_FORT.contact(T7.set(p.x,p.y,p.z),1.5,5,1.2);p.x=T7.x;p.z=T7.z;const g=y-p.y>2.2?sol(p.x,p.z):y;
    if(this.vyS){this.vyS-=GRAV*dt;if(abs(this.vyS)<.01)this.vyS=-.01;p.y+=this.vyS*dt;if(random()<dt*50&&this.vyS>0)for(const s of [-1,1])G_FX.p(FEU,p.x+cos(this.cap)*s*1.2,p.y+2.4,p.z-sin(this.cap)*s*1.2,autour0(2),-14,autour0(2),.3,.5,1.6,2.6,1.2,.4,.9,1);if(p.y<=g&&this.vyS<0){p.y=g;const w=-this.vyS;this.vyS=0;G_FX.poussiere(p.x,p.y,p.z,8,26,2);G_FX.p(ONDE,p.x,p.y+.2,p.z,0,0,0,.4,1,13,1,.85,.6,.8);G_SON?.a('robot_pas',p.x,p.y,p.z,2.2,.7);G_FX.sec=max(G_FX.sec,.8);G_ARMES.auteur=this.a_;G_ESSAIM.zone(p.x,p.y+1,p.z,7.5,(90+w*14)*(this.mul||1)*G_ESSAIM.force,{pousse:28,haut:11,brule:false,sonne:1});G_ARMES.auteur=null;if(!LISSE[icm(p.x,p.z)])G_TERRAIN.creuser(p.x,p.z,3,.5)}}else p.y+=(g-p.y)*vers(8,dt);
    const reg=G_J.lacet;if(this.v>.7){let c=atan2(this.vx,this.vz);this.dir=cos(c-reg)<-.25?-1:1;if(this.dir<0)c=angle(c+PI);this.cap=angle(this.cap+lim(angle(c-this.cap),-2.4*dt,2.4*dt))}else{this.dir=1;if(abs(angle(reg-this.cap))>1.1)this.cap=angle(this.cap+lim(angle(reg-this.cap),-1.6*dt,1.6*dt))}this.ph+=this.dir*this.v*dt/4.6;
    if(!this.vyS)for(let i=0;i<2;i++){const u=((this.ph+i*.5)%1+1)%1,b=u<.6?1:0;if(b&&!this.pas[i]&&this.v>.8){G_SON?.j('robot_pas',.75);G_FX.poussiere(p.x,p.y,p.z,2.4,6);G_FX.sec=max(G_FX.sec,.24);G_ARMES.auteur=this.a_;G_ESSAIM.zone(p.x+sin(this.cap)*1.4,p.y+.4,p.z+cos(this.cap)*1.4,2.7,150*(this.mul||1)*G_ESSAIM.force,{brule:false,sansSouffle:1,pousse:12});G_ARMES.auteur=null}this.pas[i]=b}
    this.pan=lim(angle(reg-this.cap),-1.8,1.8);const b0=this.but;if(b0){const l=hypot(b0.x-p.x,b0.z-p.z);this.til+=(lim(atan2(b0.y-p.y-4.9,max(3,l)),-.8,.9)-this.til)*vers(14,dt)}this.rec=max(0,this.rec-dt*9);this.tb=max(0,(this.tb||0)-dt);this.c-=dt;this.cm=max(0,this.cm-dt);const prep=G_J.tirP=this.feu&&!(G_TOURS.pose||G_TOURS.bloqueTir>0);this.sp=lim((this.sp||0)+dt*(prep?3:-1.4),0,1);this.ang+=this.sp*dt*30;
    if(prep&&this.sp>.6)for(let n=0;this.c<=0&&n<3;n++){this.c=max(this.c,-dt)+1/16;this.canon_()}if(this.mis_&&this.cm<=0){this.cm=4.2;this.salve_()}
  },
  canon_(){const b=this.pt('canons','bouche',T4).clone(),D=T5.copy(this.but).sub(b).normalize();if(D.dot(G_J.camDir)<.2)D.copy(G_J.camDir);D.x+=autour0(.012);D.y+=autour0(.010);D.z+=autour0(.012);D.normalize();G_ARMES.auteur=this.a_;const [k,n]=G_ARMES.balle(b.clone(),D.clone(),{deg:23*(this.mul||1),port:260,perce:3,pousse:12,brise:1.3},'balle',b.clone(),[2.8,1.5,.4],true);G_ARMES.auteur=null;if(n)G_HUD?.touche(k>0);this.rec=1;this.tb=.14;G_FX.p(ECLAT,b.x,b.y,b.z,0,0,0,.05,.5,1.3,2.8,1.35,.38,.9);if(random()<.5)G_FX.lumiere(b.x,b.y,b.z,90,1,.7,.35,20,26);G_J.recul(.30);G_J.secouer(.05);if(random()<.5)G_ARMES.douilles.ajoute(this.p.x+autour0(.5),this.p.y+4.6,this.p.z+autour0(.5),autour0(3),1.5,autour0(3),1.9)},
  salve_(){const C=G_ARMES.viser_(G_J,8,220,.55);for(let q=0;q<8;q++)apres(q*.07,()=>{if(this.pv<=0||!this.pil)return;const c=C.length?C[q%C.length]:null,b=this.pt('bras_d','missile',T4).clone(),d=G_J.camDir;G_ARMES.pr2.push({ty:'missile2',p:b,v:new V3(d.x*26+autour0(8),12+autour0(3),d.z*26+autour0(8)),t:0,cib:c?c[1]:-1,g:c?.[2],S:{zone:4.6,brise:1.3},id:this.a_,D:150*(this.mul||1),R:4.6});G_SON?.a('robot_missile',b.x,b.y,b.z,1);for(let j=0;j<4;j++)G_FX.p(FUMEE,b.x,b.y,b.z,autour0(3),hasard(0,2),autour0(3),1,.4,2.2,.5,.48,.45,.5,1.6)})},
});

// ===== 82-vestiaire.js
// Le vestiaire : quatre portants a cote de l'armurier. L'armure qu'on porte n'y est plus, celles qui ne sont pas arrivees laissent leur portant vide.
const PORTANTS={c:[8.0,-14.9],f:[10.7,-14.7],a:[13.4,-14.2],v:[16.0,-13.4]};
class Vestiaire{
  constructor(scene,ombres){const g=new T.BufferGeometry(),P=[],N=[],I=[],b=(x,y,z,X,Y,Z)=>{const q=new T.BoxGeometry(X,Y,Z);q.translate(x,y,z);const o=P.length/3;P.push(...q.attributes.position.array);N.push(...q.attributes.normal.array);for(const i of q.index.array)I.push(i+o)};
    b(0,.05,0,1.5,.1,1.3);b(0,1.15,-.52,.12,2.3,.12);b(0,2.24,-.40,.9,.08,.3);b(-.42,.6,-.52,.06,1.1,.06);b(.42,.6,-.52,.06,1.1,.06);b(0,.62,-.52,.9,.05,.05);b(.0,2.42,-.42,.62,.26,.05);
    g.setAttribute('position',new T.Float32BufferAttribute(P,3));g.setAttribute('normal',new T.Float32BufferAttribute(N,3));g.setIndex(I);const m=matiere({nom:'portant',vs:GLSL_Q+'in vec4 iA,iB;out vec3 vL;',vp:'vL=position;gP=tq(iB,position)+iA.xyz;gN=normalize(tq(iB,normal));',fs:'in vec3 vL;',fm:'vec3 q=vL*2.1;float n=texture(tBruit,q.xy+q.z*.3).r,k=texture(tBruit,q.zy*.4+.2).g;alb=mix(vec3(.10,.17,.18),vec3(.22,.10,.045),smoothstep(.42,.66,n*.7+k*.4));if(vL.y>2.28)alb=mix(vec3(.62,.24,.07),alb,.25);rug=.72;met=.35;alb*=.6+.6*n;'});
    this.l=new LotBase({index:g.index,a:{position:g.attributes.position,normal:g.attributes.normal}},8,8,['iA','iB']);this.l.monter(scene,m.m,ombres,m.pro,3)}
  // Le corps d'une armure sur son portant : bras ballants, tete basse
  dessiner(H){const vu=G_P&&(G_P.phase==='camp'||G_P.etat==='titre');this.l.debut();for(const k of CLE){const C=H.corps[k];if(k===H.cl)continue;for(const l of C.lots)l.debut();if(vu&&G_P.armureLa(k)){const [x,z]=PORTANTS[k],y=sol(x,z),P=C.pose;H.revetir(P,k,G_P.rang(k));P.repos();P.tourne('tete',.34,0,0);for(const [h,q] of [['_g',1],['_d',-1]]){P.tourne('bras1'+h,.04,0,q*.05);P.tourne('bras2'+h,-.16)}P.calcul().ecrire();const d=hypot(x-H.camPos.x,z-H.camPos.z);if(d<70)C.lots[0].ajoute(x,y+.1,z,CLASSES[k].ech,QA.setFromAxisAngle(HAUT,.12),P.ligne,5,0,0,0,0,.25+.5*U.nuit.value,0)}for(const l of C.lots)l.fin()}
    if(vu)for(const k of CLE){const [x,z]=PORTANTS[k],a=this.l.t,o=this.l.k++*8;QB.setFromAxisAngle(HAUT,.12);a[o]=x;a[o+1]=sol(x,z);a[o+2]=z;a[o+3]=1;a[o+4]=QB.x;a[o+5]=QB.y;a[o+6]=QB.z;a[o+7]=QB.w}this.l.fin()}
}
let G_VEST=null;

// ===== 84-catalogue.js
// Le catalogue : chaque classe a ses familles, et chaque arme un niveau fixe. Aucune limite : tout ce qui est debloque se prend partout.
// Une mission a seulement un niveau conseille, celui pour lequel l'Essaim est regle.
// On commence avec ce qui traine dans une caravane. Chaque arme se debloque a un nombre de prises, dans l'ordre.
// Chaque caracteristique porte de 0 a 5 etoiles, tirees au sort a chaque revision ; on garde toujours le meilleur.
// Les degats doublent tous les douze niveaux. Le jeu calcule en valeurs relatives au niveau conseille de la mission.
const SECOURS=4,PAS_NIV=12,puis=n=>2**((n-1)/PAS_NIV),EMAX=5;
// m : multiplicateur a cinq etoiles. a : ajout a cinq etoiles. ent : valeur entiere
const CAR={
  deg:{nom:'Dégâts',m:1.55},cad:{nom:'Cadence',m:1.28},charg:{nom:'Chargeur',m:1.5,ent:1},rech:{nom:'Recharge',m:.58},disp:{nom:'Précision',m:.4},port:{nom:'Portée',m:1.32},
  zone:{nom:'Souffle',m:1.3},perce:{nom:'Percée',a:5,ent:1},sauts:{nom:'Rebonds',a:8,ent:1},plomb:{nom:'Plombs',m:1.45,ent:1},large:{nom:'Largeur',m:1.7},
  // Crecerelle : ce que coute un tir, combien de cibles, et le reacteur. Foreur : le bouclier. Convoyeur : ce que coute un appel, et sa charge
  cout:{nom:'Énergie',m:.66},verrou:{nom:'Cibles',m:1.6,ent:1},cap:{nom:'Réserve',m:1.35},vol:{nom:'Vol',m:.70},rec:{nom:'Remontée',m:1.45},panne:{nom:'Panne',m:1.6},
  dur:{nom:'Résistance',m:1.7},cr:{nom:'Crédits',m:.62,ent:1},tps:{nom:'Rappel',m:.60},obus:{nom:'Charges',m:1.6,ent:1},vie:{nom:'Blindage',m:1.6},
};
// Les quatre classes. vie : segments d'armure. pas, course : metres par seconde. emp : emplacements. corps : modele. ech : taille
const CLASSES={
  c:{nom:'Chasseur',txt:'Polyvalent. Deux bonds, un sprint, trois armes. Il fait tout, et rien ne le surprend.',corps:'rempart',vie:7,pas:6.6,course:11.6,bonds:2,emp:3,noms:['Arme','Arme','Arme'],ech:1,cam:[1,1,1],grenades:3,onde:11,dep:['k1'],trait:['Armure moyenne','Course et deux bonds','Trois armes']},
  v:{nom:'Crécerelle',txt:'Elle vole. Voler et tirer puisent dans la même jauge : à zéro, c’est la panne, et elle tombe.',corps:'crecerelle',vie:5,pas:4.9,course:0,bonds:0,emp:3,noms:['Arme','Arme','Réacteur'],ech:.96,cam:[1.12,1.05,1.05],grenades:0,onde:14,dep:['VL1','VR1','VN1'],trait:['Armure faible','Vol et élans','Deux armes et un réacteur']},
  f:{nom:'Foreur',txt:'Un bras, une arme : clic gauche, clic droit. Deux paires. Lourd, lent, sauf quand ses propulseurs le lancent.',corps:'foreur',vie:8,pas:4.0,course:0,bonds:0,emp:4,noms:['Bras gauche','Bras droit','Bras gauche, 2e paire','Bras droit, 2e paire'],ech:1.12,cam:[1.18,1.25,1.2],grenades:0,onde:12,dep:['FC1','FP1','FB1'],trait:['Armure énorme','Propulseurs','Quatre armes, deux à la fois']},
  a:{nom:'Convoyeur',txt:'Il fait venir le ciel : artillerie, bombardiers, satellite, marcheur. Chaque mort, d’où qu’elle vienne, paie le prochain appel.',corps:'convoyeur',vie:5,pas:6.0,course:9.6,bonds:1,emp:4,noms:['Appel','Appel','Appel','Véhicule'],ech:1,cam:[1.05,1.05,1.05],grenades:0,onde:12,dep:['AV1','AA1','AT1'],trait:['Armure légère','Un bond','Trois appels et un véhicule']},
},CLE=Object.keys(CLASSES);
// Une classe est une armure. Elle arrive avec la campagne (des : missions tenues), puis se monte etat par etat, chez l'armurier.
// Au premier etat, aucun propulseur : on court, on saute, et c'est tout. cote, haut : poussees du Foreur. vol : part de la jauge de la Crecerelle
const ARMURES={
  c:{nom:'Chasseur',des:0,r:[{nom:'Combinaison de mine',txt:'Du tissu, trois plaques, une gourde. Tu cours, tu sautes, tu pries.',vie:5,bonds:0,grenades:0},{nom:'Un propulseur',txt:'Un seul bond, et ça tousse. L’onde de choc est branchée.',prix:80,des:3,vie:6,bonds:1,grenades:0},{nom:'Deux propulseurs et une ceinture',txt:'Deux bonds. Trois grenades à la ceinture.',prix:240,des:5,vie:7,bonds:2,grenades:3},{nom:'Armure de prime',txt:'Trois bonds, un blindage neuf. On te voit venir de loin.',prix:640,des:9,vie:8,bonds:3,grenades:4}]},
  f:{nom:'Foreur',des:3,r:[{nom:'Carcasse de foreuse',txt:'Une armure de chantier sans moteur. Énorme, lente, solide.',vie:7,cote:0,haut:0},{nom:'Vérins de côté',txt:'Les armes de mêlée te lancent sur le côté.',prix:110,des:4,vie:8,cote:1,haut:0},{nom:'Vérins complets',txt:'De côté et vers le haut, selon les armes.',prix:280,des:6,vie:8,cote:1,haut:1},{nom:'Foreur lourd',txt:'Une poussée de plus de chaque sorte, un segment de plus.',prix:700,des:10,vie:9,cote:2,haut:2}]},
  a:{nom:'Convoyeur',des:5,r:[{nom:'Gilet et radio',txt:'Une antenne et du courage. Tu cours, le ciel fait le reste.',vie:4,bonds:0},{nom:'Un propulseur',txt:'De quoi se sortir d’un mauvais pas.',prix:110,des:5,vie:5,bonds:1},{nom:'Deux propulseurs',txt:'Deux bonds.',prix:280,des:7,vie:5,bonds:2},{nom:'Armure de convoi',txt:'Deux bonds et un blindage.',prix:650,des:10,vie:7,bonds:2}]},
  v:{nom:'Crécerelle',des:6,r:[{nom:'Ailes de toile',txt:'Elle ne vole pas. Elle saute haut, et elle plane.',vie:5,cap:.55,course:8.8,plane:1},{nom:'Petit réacteur',txt:'Un vol bref. La jauge est courte.',prix:180,des:6,vie:5,cap:.75,course:8.8},{nom:'Réacteur complet',txt:'Le vol, les élans, la jauge entière.',prix:360,des:8,vie:6,cap:1.1},{nom:'Grandes ailes',txt:'Une jauge bien plus longue, deux segments de plus.',prix:700,des:11,vie:8,cap:1.4}]},
};
// La classe telle qu'on la porte vraiment, dans son etat du moment
const HABITS={},habit=cl=>{const g=lim(G_P?.rang?.(cl)??3,0,3),k=cl+g;return HABITS[k]??={...CLASSES[cl],...ARMURES[cl].r[g],nom:CLASSES[cl].nom,txt:CLASSES[cl].txt,etat:ARMURES[cl].r[g].nom,rg:g}};
const FAM={
  // ----- Ce qu'on a sous la main
  pistolet:{cl:'c',nom:'Pistolet',ef:'Six à huit balles par fourmi au début, et tu les sens passer',car:['deg','cad','charg','rech','disp'],deg:11.5,cad:5.4,charg:14,rech:1.05,port:92,perce:1,disp:.010,dispV:.0026,recul:.85,loupe:42,trait:[2.6,1.6,.6],pousse:5.5},
  carabine:{cl:'c',nom:'Carabine',ef:'Une balle, trois corps, de loin',car:['deg','cad','charg','rech','perce'],deg:138,cad:1.7,charg:8,rech:2.1,port:250,perce:3,disp:.0042,dispV:.0006,recul:1.9,loupe:27,trait:[2.5,1.7,.8],pousse:17},
  chasse:{cl:'c',nom:'Fusil de chasse',ef:'Deux coups, puis tu cours',car:['deg','plomb','rech','disp'],deg:54,cad:3.6,charg:2,rech:1.4,port:46,perce:3,plomb:13,disp:.088,dispV:.056,recul:2.9,loupe:48,trait:[2.6,1.3,.35],pousse:20},
  riveteuse:{cl:'c',nom:'Riveteuse',ef:'Cloue sur place',car:['deg','cad','charg','rech','disp'],deg:46,cad:5.6,charg:26,rech:1.9,port:95,perce:2,disp:.016,dispV:.009,recul:.55,loupe:44,trait:[1.2,1.9,2.6],pousse:4,cloue:.55},
  pm:{cl:'c',nom:'Mitraillette',ef:'Arrose, de près',car:['deg','cad','charg','rech','disp'],deg:28,cad:11.5,charg:30,rech:1.45,port:88,perce:2,disp:.022,dispV:.012,recul:.42,loupe:47,trait:[2.6,1.5,.5],pousse:5},
  // ----- De vraies armes
  fusil:{cl:'c',nom:'Fusil d’assaut',ef:'Tout, à toute distance',car:['deg','cad','charg','rech','disp','perce'],deg:34,cad:8.5,charg:40,rech:1.65,port:240,perce:3,disp:.012,dispV:.0034,recul:.62,loupe:36,trait:[2.6,1.5,.45],pousse:7},
  precision:{cl:'c',nom:'Fusil de précision',ef:'Colosses, à un kilomètre',car:['deg','cad','charg','rech','perce'],deg:760,cad:1.25,charg:6,rech:2.3,port:1500,perce:9,disp:.0010,dispV:.00005,recul:3.4,loupe:8.5,trait:[2.4,2.0,1.4],pousse:26,lunette:1},
  dispersion:{cl:'c',nom:'Double canon',ef:'Au contact',car:['deg','plomb','cad','charg','rech','disp'],deg:72,cad:1.7,charg:10,rech:1.9,port:62,perce:4,plomb:18,disp:.072,dispV:.044,recul:2.7,loupe:46,trait:[2.6,1.3,.35],pousse:18},
  // ----- L'arsenal lourd
  flamme:{cl:'c',nom:'Lance-flammes',ef:'Barrer un passage',car:['deg','port','charg','rech'],deg:92,cad:18,charg:216,rech:2.6,port:25,cone:.24,recul:.05,loupe:50,lent:.85},
  roquette:{cl:'c',nom:'Lance-roquettes',ef:'Paquets serrés, dans le défilé',car:['deg','zone','cad','charg','rech'],deg:360,cad:1.15,charg:6,rech:2.5,port:700,zone:8.5,vit:110,recul:2.6,loupe:36},
  // ----- Ce qui ne devrait pas exister
  rail:{cl:'c',nom:'Canon à rail',ef:'Files, soldates, colosses',car:['deg','large','cad','charg','rech'],deg:1200,cad:1.1,charg:6,rech:2.6,port:900,recul:3.6,loupe:20,large:1.5,charge:.34},
  trou:{cl:'c',nom:'Singularité',ef:'Tout un quartier, une fois',car:['deg','zone','charg','rech'],deg:1150,cad:.5,charg:2,rech:4.8,port:140,zone:17,vit:52,recul:2.6,loupe:42},
  // ---------- La Crecerelle. cout : energie d'un tir, ou d'une recharge quand l'arme a son accumulateur (acc)
  lance:{cl:'v',nom:'Lance',ef:'De tout près, dévastatrice',car:['deg','port','cad','cout','perce'],deg:580,cad:1.8,charg:1,rech:.1,port:48,perce:8,cout:8,charge:.34,tient:1,recul:1.7,loupe:46,pousse:15,fin:.20},
  rayon:{cl:'v',nom:'Rayon',ef:'Continu, à moyenne distance',car:['deg','charg','rech','port','cout'],deg:20,cad:20,charg:110,rech:1.5,port:150,perce:2,cout:24,acc:1,recul:.05,loupe:36,fin:.55},
  arc:{cl:'v',nom:'Arc de foudre',ef:'Saute de corps en corps, paralyse',car:['deg','sauts','port','charg','cout'],deg:47,cad:5.2,charg:34,rech:1.8,port:58,sauts:8,cout:26,acc:1,recul:.35,loupe:48},
  essaim:{cl:'v',nom:'Essaim',ef:'Traits guidés, plusieurs cibles',car:['deg','verrou','cad','cout'],deg:102,cad:1.15,charg:1,rech:.1,port:130,verrou:6,cout:13,recul:.8,loupe:46},
  plasma:{cl:'v',nom:'Bombe de plasma',ef:'Se charge, puis creuse la foule',car:['deg','zone','cad','cout'],deg:340,cad:.95,charg:1,rech:.1,port:260,zone:7,vit:58,cout:21,charge:.85,tient:1,recul:2.1,loupe:40},
  noyau:{cl:'v',nom:'Réacteur',ef:'Énergie et vol',car:['cap','vol','rec','panne'],deg:1,cap:100,vol:1,rec:1,panne:1,passif:1},
  // ---------- Le Foreur. pou : le propulseur que l'arme apporte, de cote ou vers le haut
  pieu:{cl:'f',nom:'Pieu',ef:'Perce tout sur neuf mètres',car:['deg','cad','port','perce'],deg:430,cad:1.55,charg:1,rech:.1,port:9,perce:9,recul:1.9,pousse:24,pou:'cote',melee:1},
  masse:{cl:'f',nom:'Masse',ef:'Se charge, écrase un cercle',car:['deg','zone','cad'],deg:520,cad:.80,charg:1,rech:.1,port:5,zone:7.5,charge:.75,tient:1,recul:3,pousse:30,pou:'cote',melee:1},
  bouclier:{cl:'f',nom:'Bouclier',ef:'Bloque, et renvoie au bon moment',car:['dur','rech'],deg:1,dur:420,charg:1,rech:6.5,port:0,recul:0,pou:'haut',passif_:1},
  rotatif:{cl:'f',nom:'Rotatif de bras',ef:'La marée',car:['deg','cad','charg','rech','disp','perce'],deg:10,cad:38,charg:240,rech:3.6,port:210,perce:2,disp:.028,dispV:.028,recul:.16,lent:.7,trait:[2.8,1.3,.35],pousse:4,pou:'haut'},
  canon:{cl:'f',nom:'Canon de poing',ef:'Un tir, un trou',car:['deg','zone','cad','charg','rech'],deg:330,cad:1.05,charg:4,rech:2.9,port:520,zone:4.6,vit:170,recul:3.6,perce:1},
  mortier:{cl:'f',nom:'Mortier de bras',ef:'Trois obus par-dessus les murs',car:['deg','zone','obus','charg','rech'],deg:210,cad:.7,charg:4,rech:3.4,port:150,zone:6,obus:3,recul:2.4},
  missiles:{cl:'f',nom:'Paniers de missiles',ef:'Une salve qui cherche ses cibles',car:['deg','verrou','cad','rech'],deg:120,cad:.55,charg:3,rech:4.2,port:240,verrou:6,zone:3.4,recul:1.2,pou:'haut'},
  bruleur:{cl:'f',nom:'Brûleur',ef:'Dix-huit mètres de feu',car:['deg','port','charg','rech'],deg:62,cad:18,charg:150,rech:3.0,port:18,cone:.30,recul:.05,lent:.85,pou:'cote'},
  // ---------- Le Convoyeur. cr : prises necessaires pour rappeler. tps : ou bien des secondes. delai : temps d'arrivee
  ventouse:{cl:'a',nom:'Ventouses',ef:'Colle, puis fais sauter',car:['deg','zone','charg','rech'],deg:118,cad:3.2,charg:12,rech:2.0,port:120,zone:4.6,vit:46,recul:.7,loupe:44},
  appui:{cl:'a',nom:'Appui volant',ef:'Une rafale venue du ciel',car:['deg','obus','tps'],deg:120,cad:1,charg:1,rech:.1,port:420,zone:2.8,obus:16,tps:9.5,delai:1.0,appel:1,recul:.3,loupe:34},
  poste:{cl:'a',nom:'Poste de tir',ef:'Une tourelle, quarante secondes',car:['deg','tps'],deg:10,cad:1,charg:1,rech:.1,port:14,obus:1,tps:26,vieS:42,appel:1,recul:.1,loupe:48},
  fumigene:{cl:'a',nom:'Artillerie',ef:'Un fumigène, puis les obus',car:['deg','zone','obus','cr'],deg:235,cad:1,charg:1,rech:.1,port:60,zone:7.5,obus:12,cr:70,delai:2.4,ray:15,appel:1,recul:.2,loupe:46},
  bombardier:{cl:'a',nom:'Bombardiers',ef:'Une ligne rasée, de part en part',car:['deg','zone','obus','cr'],deg:330,cad:1,charg:1,rech:.1,port:600,zone:9,obus:10,cr:240,delai:2.2,appel:1,recul:.1,loupe:34},
  guide:{cl:'a',nom:'Missiles guidés',ef:'Ils tombent là où pointe ton laser',car:['deg','zone','obus','cr'],deg:300,cad:1,charg:1,rech:.1,port:700,zone:5.5,obus:8,cr:150,charge:1.3,appel:1,recul:.1,loupe:26},
  satellite:{cl:'a',nom:'Satellite',ef:'Un rayon que ton regard promène',car:['deg','cr'],deg:150,cad:1,charg:1,rech:.1,port:700,cr:420,appel:1,recul:.1,loupe:34},
  soin:{cl:'a',nom:'Poste de soin',ef:'Répare ton armure, les Baudets, le camp',car:['deg','obus','tps'],deg:1,cad:1,charg:1,rech:.1,port:12,obus:2,tps:44,vieS:20,ray:12,appel:1,recul:.1,loupe:48},
  marcheur:{cl:'a',nom:'Marcheur',ef:'Monte dedans',car:['deg','vie','cr'],deg:1,vie:1,cr:340,port:60,appel:1,vehicule:1,recul:.1,loupe:48},
};
// id, famille, niveau, prises pour la debloquer, nom, ce qu'elle a de particulier, valeurs changees (x… : multiplie la base)
const ARMES=[
  ['k1','pistolet',1,0,'Pistolet de service','Quatorze balles. Il en faut six ou sept par ouvrière, au début : la carapace s’enfonce, puis elle lâche.',{}],
  ['c1','carabine',2,12,'Carabine de convoi','Un levier, huit balles. Deux cent cinquante mètres, si tu prends le temps de viser.',{}],
  ['h1','chasse',3,80,'Fusil de chasse','Deux canons sciés. Tout ce qui est devant recule ou tombe. Ensuite, il faut recharger.',{}],
  ['v1','riveteuse',4,170,'Riveteuse','L’outil des Baudets. Chaque rivet cloue sa cible une demi-seconde.',{}],
  ['m1','pm',5,330,'Mitraillette de fortune','Un tube, un ressort, trente balles qui partent toutes seules.',{}],
  ['c2','carabine',7,520,'Carabine longue','Dix balles, une lunette récupérée, cinq corps d’affilée.',{xdeg:1.12,charg:10,perce:5,port:420,loupe:19}],
  ['f1','fusil',8,760,'Fusil d’assaut','La première vraie arme de guerre. Quarante balles qui traversent.',{}],
  ['p1','precision',9,1050,'Fusil de précision','Une balle, une plaque. Porte à plus d’un kilomètre.',{}],
  ['d1','dispersion',10,1400,'Double canon','Dix-huit plombs, dix cartouches. Ouvre la première ligne et la projette.',{}],
  ['l1','flamme',11,1850,'Lance-flammes','Un mur de feu de vingt-cinq mètres. L’Essaim le contourne.',{}],
  ['h2','chasse',12,2300,'Quatre canons','Quatre coups au lieu de deux, sans relever les yeux.',{charg:4,rech:2.2,xdeg:1.05}],
  ['r1','roquette',12,2750,'Lance-roquettes','Un cratère par tir. Vise le défilé.',{zone:8.4,xdeg:1.1}],
  ['v2','riveteuse',13,3300,'Riveteuse à chaud','Les rivets sortent rouges. Ce qu’ils clouent brûle.',{xdeg:.95,feuB:4}],
  ['f2','fusil',15,4600,'Fusil à rafales','Cinq balles serrées par pression, presque au même endroit.',{xdeg:1.35,rafale:5,cad:15,charg:45}],
  ['p2','precision',17,6200,'Casse-dalle','Balle à noyau lourd : double dégât sur les armures.',{brise:2.2,xdeg:.95}],
  ['t1','rail',18,7100,'Canon à rail','Une charge, un silence, une tranchée.',{}],
  ['r2','roquette',19,8100,'Salve','Quatre petites roquettes d’un coup, en éventail.',{xdeg:.5,salve:4,zone:5.4,cad:.8,charg:4}],
  ['s1','trou',20,9300,'Singularité','Aspire la masse en un point, puis la referme.',{}],
  ['h3','chasse',21,10500,'Slugs','Deux blocs d’acier au lieu des plombs. Ouvre une soldate de face.',{xdeg:7.5,plomb:2,disp:.018,dispV:.008,perce:6,port:110,brise:1.6,bloc:1,car:['deg','cad','rech','disp','perce']}],
  ['m2','pm',22,11700,'Double chargeur','Soixante balles, et presque le temps de les compter.',{charg:60,xdeg:1.08}],
  ['l2','flamme',22,12900,'Napalm','Ce qui coule au sol brûle trois fois plus longtemps.',{xdeg:.9,nap:3}],
  ['f3','fusil',24,15500,'Perce-rang','Plus lent, plus lourd : traverse huit corps d’affilée.',{xdeg:1.7,cad:6,perce:8,charg:36,xrecul:1.4}],
  ['d2','dispersion',25,16900,'Balayeur','Trente plombs, gerbe très large. À bout de souffle, il fait le vide.',{xdeg:.74,plomb:30,xdisp:1.55,xdispV:1.6}],
  ['k2','pistolet',27,19900,'Longue portée','Canon long, seize balles qui traversent.',{xdeg:6.5,charg:16,perce:3,port:320,disp:.006}],
  ['r3','roquette',28,21500,'Roquette lourde','Lente à charger. Un trou de vingt-six mètres dans la masse.',{xdeg:1.8,zone:13,cad:.7,charg:2,rech:3.5,vit:85,xrecul:1.4}],
  ['t2','rail',28,23100,'Rail large','Une tranchée de cinq mètres.',{large:2.6,xdeg:.85}],
  ['c3','carabine',29,24800,'Carabine à noyau','Chaque balle traverse douze corps, sans dévier.',{xdeg:1.2,perce:12,brise:1.4}],
  ['p3','precision',30,26600,'Semi-automatique','Dix coups presque sans pause. Moins fort, plus vite.',{xdeg:.6,cad:2.6,charg:10,xrecul:.6}],
  ['v3','riveteuse',30,28400,'Riveteuse lourde','Plus lente. Chaque rivet cloue trois corps ensemble.',{xdeg:2.1,cad:3.6,perce:3,cloue:1.1,charg:20}],
  ['l3','flamme',31,30300,'Lance longue','Un jet étroit qui porte à quarante-deux mètres.',{port:42,cone:.13,xdeg:1.15}],
  ['d3','dispersion',32,32200,'Souffle de dragon','Les plombs brûlent, et ce qu’ils touchent aussi.',{xdeg:.95,feuB:5}],
  ['r4','roquette',32,34200,'Grappe','Se divise en sept charges avant de toucher.',{xdeg:.55,grappe:7,zone:6,charg:4}],
  ['f4','fusil',33,36300,'Fusil incendiaire','Chaque balle met le feu. Une file touchée brûle entière.',{xdeg:.95,feuB:4,cad:9}],
  ['m3','pm',33,38400,'Mitraillette à ricochets','Les balles qui tuent repartent vers la suivante.',{xdeg:1.0,rico:1,charg:45}],
  ['s2','trou',34,42900,'Puits jumeaux','Quatre charges plus petites.',{charg:4,zone:14,xdeg:.8,cad:.9}],
  ['t3','rail',36,47800,'Rail double','Huit coups, deux fois plus vite.',{xdeg:.72,cad:1.9,charg:8,charge:.16}],
  ['k3','pistolet',37,50400,'Main lourde','Six balles, six explosions.',{xdeg:8.3,charg:6,cad:2.6,eclat:3.2,xrecul:2.6}],
  ['h4','chasse',38,53100,'Tonnerre','Deux coups qui soufflent tout sur douze mètres.',{xdeg:1.5,plomb:20,eclat:1.6,xrecul:1.3}],
  ['p4','precision',39,55900,'Obus long','La balle explose au bout de sa course.',{xdeg:.85,eclat:7,eclatD:.6}],
  ['f5','fusil',40,58800,'Fusil à éclats','Chaque balle éclate à l’impact et fauche deux mètres.',{xdeg:1.0,eclat:2.4,cad:8,charg:44}],
  ['l4','flamme',41,61800,'Flamme bleue','Courte, blanche au cœur, et presque deux fois plus chaude.',{xdeg:1.85,port:22,charg:150}],
  ['c4','carabine',42,65000,'Dernière prière','Six balles. Chacune ouvre une rangée entière, et le colosse au bout.',{xdeg:2.2,charg:6,perce:30,brise:1.9,cad:1.2,xrecul:1.5}],
  ['r5','roquette',42,68300,'Perce-blindage','Rapide, droite. Faite pour les colosses.',{xdeg:2.1,zone:5.5,vit:230,brise:2.6,charg:5}],
  ['v4','riveteuse',43,71700,'Clouteuse','Dix rivets par seconde. Rien ne bouge plus.',{xdeg:1.05,cad:10,charg:60,cloue:.8}],
  ['d4','dispersion',44,75300,'Automatique','Vingt-quatre cartouches, sans relever le doigt.',{xdeg:.78,cad:3.4,charg:24,xrecul:.6}],
  ['f6','fusil',46,82900,'Dernier rempart','Les balles qui tuent repartent vers la suivante, deux fois.',{xdeg:1.15,rico:2,cad:11,charg:60,perce:5}],
  ['p5','precision',47,91100,'Traverse-montagne','Traverse une armée entière, et le colosse derrière.',{xdeg:1.7,cad:.6,charg:3,perce:60,brise:1.4,xrecul:1.5}],
  ['l5','flamme',47,95400,'Fournaise','Un éventail de trente-deux mètres.',{port:32,cone:.40,xdeg:1.6,nap:1.6}],
  ['t4','rail',48,99900,'Sillon','La tranchée prend feu derrière le tir.',{xdeg:1.35,large:1.9,sillon:1,brise:1.5}],
  ['r6','roquette',49,104600,'Avant-dernier mot','Une seule roquette. Recule.',{car:['deg','zone','cad','rech'],xdeg:3.6,zone:24,charg:1,cad:.5,rech:6.2,vit:75,xrecul:2}],
  ['s3','trou',50,110000,'Horizon','Un seul puits. Il avale un quartier.',{car:['deg','zone','rech'],charg:1,zone:27,xdeg:1.6,rech:7}],
  // ---------- La Crecerelle
  ['VL1','lance',1,0,'Lance d’atelier','Un cristal fêlé, deux branches. De près, rien ne lui résiste ; à quarante mètres, elle chatouille.',{}],
  ['VR1','rayon',1,0,'Rayon de balisage','Il servait à marquer la piste. Il brûle, un peu.',{port:95,deg:15,charg:80}],
  ['VN1','noyau',1,0,'Réacteur de service','Cent unités. Il fait ce qu’il peut.',{}],
  ['VA1','arc',4,-1,'Arc de foudre','La décharge saute entre huit corps et les paralyse.',{}],
  ['VE1','essaim',6,-1,'Six traits','Six cibles devant toi, six traits. Ils contournent les murs.',{}],
  ['VN2','noyau',7,-1,'Réacteur léger','Il vole presque pour rien. Il garde peu.',{cap:84,vol:.62}],
  ['VL2','lance',8,-1,'Lance double','Deux fois plus vite, un peu moins fort.',{xdeg:.72,cad:3.2,cout:5.4,charge:.17}],
  ['VP1','plasma',9,-1,'Bombe de plasma','Tiens le clic : elle grossit. Lâche : un cratère de quatorze mètres.',{}],
  ['VR2','rayon',11,-1,'Rayon continu','Traverse trois corps à cent cinquante mètres.',{perce:3}],
  ['VA2','arc',13,-1,'Arc long','Frappe à cent mètres.',{port:100,sauts:8,xdeg:1.1}],
  ['VN3','noyau',14,-1,'Grande réserve','Cent soixante unités. Lourd à remonter.',{cap:160,rec:.84,vol:1.12}],
  ['VE2','essaim',15,-1,'Nuée','Seize traits plus faibles, seize cibles.',{verrou:16,xdeg:.50,cout:17}],
  ['VL3','lance',17,-1,'Longue lance','Porte à quatre-vingts mètres, et perce neuf corps.',{port:80,perce:9,xdeg:1.05,cout:11}],
  ['VP2','plasma',19,-1,'Pluie de plasma','Cinq bombes d’un coup, en éventail.',{salve:5,xdeg:.42,zone:5.4,cout:24}],
  ['VR3','rayon',22,-1,'Rayon à vif','Plus court, deux fois plus chaud.',{xdeg:1.9,port:90,charg:80}],
  ['VN4','noyau',24,-1,'Réacteur nerveux','La panne dure deux fois moins, tout remonte plus vite.',{rec:1.35,panne:1.9,cap:104}],
  ['VA3','arc',26,-1,'Nappe','Vingt corps d’un coup.',{sauts:20,xdeg:.80,cout:30}],
  ['VL4','lance',29,-1,'Perce-cœur','Une seule frappe, longue à venir. Elle ouvre un colosse.',{xdeg:3.4,charge:1.0,cad:.7,cout:26,brise:2.4,perce:14}],
  ['VE3','essaim',32,-1,'Traits lourds','Quatre traits, quatre explosions.',{verrou:4,xdeg:2.3,zone:4.5,cout:19}],
  ['VP3','plasma',34,-1,'Soleil','Une bombe énorme, lente. Pars.',{xdeg:2.4,zone:14,charge:1.6,cout:46,vit:40}],
  ['VN5','noyau',36,-1,'Réacteur de vitesse','Voler ne coûte presque rien, et la réserve suit.',{cap:124,vol:.55,rec:1.1}],
  ['VR4','rayon',39,-1,'Trois faisceaux','Trois rayons serrés, neuf corps.',{perce:9,xdeg:1.35,cout:32}],
  ['VL5','lance',42,-1,'Éventail','Six lames à la fois, sur trente mètres.',{lames:6,xdeg:.62,port:34,cad:2.2,cout:12}],
  ['VA4','arc',45,-1,'Orage','Plus fort, plus loin entre les corps.',{xdeg:1.5,sauts:14,bond:14}],
  ['VE4','essaim',48,-1,'Ciel entier','Trente traits. Il n’y a plus de derrière.',{verrou:30,xdeg:.72,cout:26}],
  ['VN6','noyau',50,-1,'Cœur d’étoile','Deux cents unités, et la panne n’est qu’un hoquet.',{cap:200,vol:.60,rec:1.5,panne:2.6}],
  // ---------- Le Foreur
  ['FC1','canon',1,0,'Vieux canon','Trois obus, un recul de mule.',{deg:210,charg:3,zone:3.8,port:190}],
  ['FP1','pieu',1,0,'Pieu de galerie','Il perçait la roche. Neuf mètres, tout ce qui est devant. Ses propulseurs te lancent de côté.',{}],
  ['FB1','bouclier',1,0,'Porte de galerie','Elle bloque devant, chauffe, et te porte vers le haut. Levée au dernier moment, elle renvoie.',{}],
  ['FO1','rotatif',4,-1,'Rotatif de bras','Trente-huit obus par seconde, au bout du poing. Tu peux en porter deux.',{}],
  ['FF1','bruleur',6,-1,'Brûleur de forge','Dix-huit mètres de feu, et un propulseur de côté.',{}],
  ['FM1','masse',7,-1,'Masse hydraulique','Tiens le clic, puis lâche : tout tombe sur sept mètres.',{}],
  ['FT1','mortier',9,-1,'Mortier de bras','Trois obus en cloche, là où tu regardes.',{}],
  ['FS1','missiles',11,-1,'Panier à six','Six missiles, six cibles.',{}],
  ['FC2','canon',12,-1,'Canon de poing','Quatre obus. Le bras droit de l’argumentation.',{}],
  ['FP2','pieu',14,-1,'Double pieu','Deux coups par pression, moins profonds.',{xdeg:.66,double:1,cad:1.35}],
  ['FB2','bouclier',16,-1,'Tour de siège','Très large, très lourde. Presque rien ne passe.',{dur:900,lentB:.5,arc_:1.35}],
  ['FO2','rotatif',18,-1,'Rotatif lourd','Plus lent, chaque obus traverse quatre corps.',{cad:22,xdeg:2.0,perce:4,charg:200}],
  ['FM2','masse',21,-1,'Trois coups','Plus petite, et sans attendre.',{xdeg:.60,charge:.22,cad:2.0,zone:5.6}],
  ['FT2','mortier',23,-1,'Batterie','Sept obus par salve.',{obus:7,xdeg:.62,charg:3}],
  ['FF2','bruleur',25,-1,'Brûleur long','Vingt-huit mètres, jet étroit.',{port:28,cone:.16,xdeg:1.15}],
  ['FS2','missiles',27,-1,'Panier à seize','Une pluie qui trie ses cibles.',{verrou:16,xdeg:.55}],
  ['FC3','canon',29,-1,'Canon à éclats','L’obus s’ouvre à l’impact, sur neuf mètres.',{zone:9,xdeg:.95}],
  ['FP3','pieu',31,-1,'Pieu long','Seize mètres, une rangée entière.',{port:16,perce:20,xdeg:1.1}],
  ['FB3','bouclier',33,-1,'Miroir','Peu solide, mais il renvoie bien plus longtemps.',{dur:340,miroir:.55}],
  ['FO3','rotatif',35,-1,'Rotatif brûlant','Les obus mettent le feu.',{feuB:3,xdeg:1.0}],
  ['FM3','masse',38,-1,'Séisme','Une fissure part devant toi, sur quarante mètres.',{xdeg:1.7,zone:9,fissure:40,cad:.6,charge:1.0}],
  ['FT3','mortier',40,-1,'Obus lourds','Un seul obus. Treize mètres de rayon.',{obus:1,zone:13,xdeg:3.0,cad:.5,car:['deg','zone','charg','rech']}],
  ['FC4','canon',43,-1,'Briseur','Fait pour les colosses, et pour ce qu’il y a derrière.',{xdeg:3.2,brise:2.4,vit:260,charg:3,zone:4}],
  ['FS3','missiles',45,-1,'Panier lourd','Six gros missiles.',{xdeg:2.4,zone:7,verrou:6}],
  ['FP4','pieu',47,-1,'Foreuse vivante','Il frappe quatre fois par seconde.',{cad:4.2,xdeg:.92}],
  ['FB4','bouclier',49,-1,'Dernière porte','Rien ne l’a encore ouverte.',{dur:2000,miroir:.4}],
  ['FO4','rotatif',50,-1,'Tempête d’acier','Soixante-dix obus par seconde, par bras.',{cad:70,charg:700,xdeg:1.1}],
  // ---------- Le Convoyeur
  ['AV1','ventouse',1,0,'Ventouses','Douze bombes qui collent à tout. Clic droit pour les faire sauter.',{}],
  ['AA1','appui',1,0,'Vieux monomoteur','Il passe une fois, il tire, il revient dix secondes plus tard.',{obus:12,deg:95}],
  ['AT1','poste',1,0,'Tourelle pliante','Une petite tourelle, posée en une seconde. Elle tient quarante secondes.',{}],
  ['AF1','fumigene',3,-1,'Mortiers de la caravane','Lance le fumigène, écarte-toi. Douze obus sur trente mètres.',{}],
  ['AH1','soin',5,-1,'Poste de soin','Vingt secondes d’abri : ton armure remonte, les Baudets et la tôle aussi.',{}],
  ['AB1','bombardier',7,-1,'Un bombardier','Tiens le clic pour tracer la ligne, lâche pour lancer.',{avions:1}],
  ['AM1','marcheur',8,-1,'Marcheur de location','Il tombe du ciel. Monte dedans avec E.',{}],
  ['AG1','guide',10,-1,'Huit missiles','Garde le laser sur la cible jusqu’au bout.',{}],
  ['AV2','ventouse',11,-1,'Ventouses serrées','Vingt bombes, plus petites, deux fois plus vite.',{charg:20,cad:7,xdeg:.72}],
  ['AA2','appui',13,-1,'Canonnière','Vingt-quatre obus de gros calibre.',{obus:24,zone:3.6}],
  ['AT2','poste',15,-1,'Trois tourelles','Trois d’un coup, en éventail.',{obus:3,tps:30,car:['deg','obus','tps']}],
  ['AF2','fumigene',17,-1,'Batterie lourde','Des obus deux fois plus gros, plus lents.',{xdeg:1.9,zone:12,obus:9,delai:3.4,cr:120}],
  ['AS1','satellite',20,-1,'Satellite','Un rayon descend du ciel et suit ton regard.',{}],
  ['AB2','bombardier',22,-1,'Escadrille','Trois avions côte à côte.',{avions:3,cr:300}],
  ['AM2','marcheur',25,-1,'Marcheur de guerre','Deux fois plus de blindage, deux fois plus de feu.',{xdeg:1.3,vie:1.9,cr:380}],
  ['AG2','guide',27,-1,'Vingt missiles','Moins forts, et ils n’arrêtent pas.',{obus:20,xdeg:.62}],
  ['AV3','ventouse',29,-1,'Charges creuses','Peu de bombes. Chacune ouvre une plaque.',{charg:6,xdeg:3.2,brise:2.4,zone:4}],
  ['AH2','soin',31,-1,'Infirmerie','Un cercle de vingt mètres, trente secondes.',{ray:20,vieS:30,obus:3}],
  ['AA3','appui',33,-1,'Double passage','Deux appareils se croisent.',{obus:30,passes:2,zone:3.2}],
  ['AF3','fumigene',35,-1,'Tapis d’obus','Quarante obus sur soixante mètres.',{obus:40,ray:30,cr:210}],
  ['AT3','poste',37,-1,'Lance-flammes de poste','Deux tourelles qui brûlent.',{flamme:1,obus:2}],
  ['AB3','bombardier',40,-1,'Napalm','La ligne brûle longtemps après leur passage.',{avions:3,nap:1,cr:320}],
  ['AS2','satellite',43,-1,'Trois rayons','Ils tournent autour de ton regard.',{rayons:3,cr:560}],
  ['AG3','guide',45,-1,'Perce-montagne','Quatre missiles énormes.',{obus:4,xdeg:3.6,zone:11,cr:260}],
  ['AM3','marcheur',47,-1,'Le Vieux','Il a fait les neuf caravanes. Il n’est jamais tombé.',{xdeg:2.1,vie:3.6,cr:520}],
  ['AB4','bombardier',50,-1,'Le dernier vol','Neuf avions. Il ne reste rien.',{avions:9,xdeg:1.2,cr:620}],
].map(([id,f,n,pr,nom,txt,{car,...d}])=>({id,f,n,pr,nom,txt,d,cl:FAM[f].cl,car:car||FAM[f].car}));
// Combien de prises pour une arme de niveau n : la meme courbe pour toutes les classes. A niveau egal, la suivante attend un peu plus.
// Calee sur des campagnes entieres jouees au robot : environ 12 000 prises en contrat simple, 30 000 apres le contrat lourd. La derniere arme demande d'y revenir
const COURBE_PR=[[1,0],[2,12],[3,80],[4,185],[5,330],[6,425],[7,520],[8,760],[9,1050],[10,1400],[11,1800],[12,2250],[13,2800],[14,3400],[15,4050],[16,4800],[17,5650],[18,6550],[19,7500],[20,8500],[22,10500],[25,13800],[30,20000],[35,27500],[40,36000],[45,46000],[50,60000]];
{const vu={};for(const a of [...ARMES].sort((a,b)=>a.n-b.n))if(a.pr<0||a.cl==='c'&&a.n>8){let i=0;while(i<COURBE_PR.length-2&&COURBE_PR[i+1][0]<a.n)i++;const [n0,p0]=COURBE_PR[i],[n1,p1]=COURBE_PR[i+1],k=a.cl+a.n;vu[k]=(vu[k]||0)+1;a.pr=round((p0+(p1-p0)*(a.n-n0)/(n1-n0))*(1+.08*(vu[k]-1))/5)*5}}
const PAR_ID=Object.fromEntries(ARMES.map(a=>[a.id,a])),PAR_PRISES=[...ARMES].sort((a,b)=>a.pr-b.pr),PRISES_CL=Object.fromEntries(CLE.map(k=>[k,PAR_PRISES.filter(a=>a.cl===k)]));
// Valeurs reelles d'une arme avec ses etoiles. plafond : niveau maximal de la bataille, qui sert d'unite aux degats
function valeurs(a,e={},plafond=null){
  const F=FAM[a.f],S={...F,...a.d,nom:a.nom,ef:F.ef,id:a.id};for(const k in a.d)if(k[0]==='x'){const q=k.slice(1);S[q]=(a.d[q]??F[q])*a.d[k];delete S[k]}if(a.d.disp&&!a.d.dispV)S.dispV=a.d.disp*.4;
  for(const k of a.car){const C=CAR[k],n=(e[k]||0)/EMAX,v=S[k],f=C.m?mix(1,C.m,n):1;S[k]=C.a?v+round(C.a*n):C.ent?floor(v*f+.001):v*f;if(k==='disp')S.dispV*=f}
  S.niv=a.n;S.pw=puis(a.n);S.deg*=plafond?S.pw/puis(plafond):S.pw;S.rel=plafond?S.pw/puis(plafond):1;return S;
}
const etoiles=e=>Object.values(e||{}).reduce((s,v)=>s+v,0),etMax=a=>a.car.length*EMAX;
// ---------- Niveau conseille d'une mission (d : difficulte, g : numero de 0 a 14). L'Essaim est regle pour lui
const CONSEIL=[[2,3,4,5,6,8,9,10,12,13,14,16,17,18,20],[22,23,24,25,26,28,29,30,32,33,34,36,37,38,40],[41,42,42,43,44,44,45,46,46,47,48,48,49,50,50]],plafond=(d,g)=>CONSEIL[d][lim(g,0,NG-1)];
// Une revision : plus l'arme est loin sous le plafond, et plus on a pris de risques, meilleure elle est
function jet(a,c,q=0){const k=mix(7.0,1.9,lim((c+1-a.n)*.034+q,0,1)),e={};for(const n of a.car)e[n]=min(EMAX,floor((EMAX+.999)*random()**k));return e}
// Range une arme dans le profil. Renvoie ce qui a change. Un doublon sans interet n'est pas perdu : au troisieme, la caracteristique la plus faible gagne une etoile
function recevoir(prof,{id,e}){
  const a=PAR_ID[id],o=prof.armes[id],K=a.car;if(!o){prof.armes[id]={e:{...e},n:1};return {id,neuf:1,av:{},ap:{...e},jet:e,gain:etoiles(e)}}
  const av={...o.e};o.n++;let g=0;for(const k of K)if((e[k]||0)>(o.e[k]||0)){g+=e[k]-(o.e[k]||0);o.e[k]=e[k]}let secours=null;if(g)o.s=0;else if((o.s=(o.s||0)+1)>=SECOURS){o.s=0;const F=K.filter(k=>(o.e[k]||0)<EMAX).sort((x,y)=>(o.e[x]||0)-(o.e[y]||0));if(F.length){secours=F[0];o.e[secours]=(o.e[secours]||0)+1;g=1}}
  return {id,av,ap:{...o.e},jet:e,gain:g,secours,plein:etoiles(av)>=etMax(a),reste:g?0:SECOURS-(o.s||0)};
}
// Gain promis : si le jet n'apporte rien, la caracteristique la plus faible prend une etoile
function assurer(prof,r){const o=prof.armes[r.id],F=PAR_ID[r.id].car.filter(k=>(o.e[k]||0)<EMAX).sort((x,y)=>(o.e[x]||0)-(o.e[y]||0));if(r.gain||!F.length)return r;o.s=0;o.e[F[0]]=(o.e[F[0]]||0)+1;return {...r,ap:{...o.e},gain:1,secours:F[0],reste:0}}
// Le defi : on choisit tout, sur sa propre base, sans rien gagner ni perdre
const DEFI0={n:1500,V:['S'],s:3,a:1,col:3,h:1.2,sous:0,reine:0},CAMP0=()=>({mat:0,soute:0,etat:0,base:[],acquis:{},fouille:{c:0,m:0}}),PROFIL0=()=>({v:4,cl:'c',arm:{c:0,v:0,f:0,a:0},armes:Object.fromEntries(ARMES.filter(a=>!a.pr).map(a=>[a.id,{e:{},n:1}])),prises:{c:0,v:0,f:0,a:0},fait:{},eq:Object.fromEntries(CLE.map(k=>[k,CLASSES[k].dep.slice()])),der:[0,0],tues:0,colosses:0,parties:0,temps:0,camp:[CAMP0(),CAMP0(),CAMP0()],soldat:{nom:'',coul:0,emb:0},plans:[null,null,null],atelier:{mat:0,base:[],sol:[],acquis:{},etat:4,defi:{...DEFI0}}});

// ===== 85-armes.js
// L'arsenal : tirer, toucher, exploser. Les armes elles-memes sont dans le catalogue ; ici, S porte leurs valeurs et leurs effets.
const FAMS=Object.keys(FAM);
const FOUDRE_M=450,GRENADES_MAX=3,GRENADE_T=11,PRO_A=new V3(),PRO_D=new V3();
class Arsenal{
  constructor(scene,ombres){
    // Deux exemplaires possibles : le Foreur peut porter la meme arme a chaque bras
    this.lots={};this.poses={};for(const f of FAMS){const n=modA(f);if(!M[n]?.os||this.lots[n])continue;this.lots[n]=new LotActeur(scene,ombres,n,0,2,'arme');this.poses[n]=FAM[f].cl==='f'||n==='arme_roquette'||n==='arme_flamme'?[new Pose(n),new Pose(n)]:[new Pose(n)]}
    if(M.bombe_ventouse)this.lv=[0,1].map(l=>new LotPiece(scene,ombres,'bombe_ventouse',l,40));if(M.avion)this.la=[0,1].map(l=>new LotPiece(scene,ombres,'avion',l,12));this.eA=1;const so=M.lampe_camp?'lampe_camp':M.caisses_camp?'caisses_camp':null;if(so)this.ls=new LotPiece(scene,ombres,so,0,4);
    this.lp={};for(const n of ['grenade','roquette_mun'])if(M[n]&&!M[n].os)this.lp[n]=new LotPiece(scene,ombres,n,0,24);
    this.douilles=new Douilles(scene,ombres);this.pr=[];this.feux=[];this.trous=[];this.foudre=null;this.creerFoudre();this.creerTrou();this.vider();
  }
  vider(){this.slots=[];this.i=0;this.ch=0;this.pr.length=0;for(const t of this.trous){t.m.visible=false;t.vif=0}this.feux.length=0;this.foudre=null;for(const m of this.fms)m.visible=false;this.charge=0;this.grenades=G_J?.K?.grenades||0;this.grT=0;this.serie=0;this.serieT=0;this.record=0;this.vents=[];this.pr2=[];this.frappes=[];this.soignes=[];this.deux=[null,null];this.paires=null;this.auteur=null;this.laser=null;this.veh=null;this.noyau=null}
  // Le Foreur a deux armes en main : la premiere qui existe sert de reference a l'affichage
  get a(){return this.paires?this.deux[1]||this.deux[0]:this.slots[this.i]}
  choisir(i){if(i===this.i||!this.slots[i]||G_J.saisi||G_J.mort)return;this.i=i;this.ch=.42;for(const s of this.slots){s.ra=0;s.spin=0;s.ap=0;s.deb=null;s.app=true}G_SON?.j('change',.9)}
  // Une arme rangee continue de se recharger : passer a l'autre fait gagner ce temps
  recharger(){if(this.paires){for(const s of this.deux)if(s)this.recharge(s,G_J);return}const a=this.a;if(!a||a.r>0||a.m>=a.s.charg||G_J.saisi)return;if(G_J.cl!=='c'){this.recharge(a,G_J);return}a.r=a.rT=a.s.rech;a.son=0;a.jet=0;const c=a.f==='chasse';G_SON?.j(c&&SONS.chasse_ouvre?'chasse_ouvre':a.f==='riveteuse'&&SONS.riveteuse_tambour?'riveteuse_tambour':'chargeur_sort',.9)}
  // ---------- Morts comptees : la Foudre se charge, les grandes series ralentissent le temps
  compter(){}
  // Toute mort compte, quelle qu'en soit la cause
  unMort(k=1,tour=false){G_P?.tue(k);if(!this.foudre)this.charge=min(1,this.charge+k*(tour?.25:1)/FOUDRE_M);if(tour)return;G_J.nourrir(k);if(this.serieT<=0)this.serie=0;this.serie+=k;this.serieT=1.1;if(this.serie>this.record)this.record=this.serie}
  maj(dt,J,actif){
    const cl=J.cl,GM=J.K.grenades;if(this.grenades<GM){this.grT+=dt;if(this.grT>=GRENADE_T){this.grT=0;this.grenades++;G_SON?.j(SONS.grenade_prete?'grenade_prete':'ui_survol',.8)}}else this.grT=0;
    this.serieT-=dt;this.ch=max(0,this.ch-dt);const a=this.a,bot=J.bot;if(actif&&!bot){if(this.paires){for(let i=0;i<2;i++)if(appuyeA('Digit'+(i+1)))this.paire(i);if(souris.molette){souris.molette=0;this.paire(1-this.ip)}}else for(let i=0;i<4;i++)if(appuyeA('Digit'+(i+1)))this.choisir(i);if(souris.molette&&J.lunette>.4){J.gros=souris.molette<0?2.2:1;souris.molette=0;G_SON?.j('ui_survol',.7)}if(souris.molette){let i=this.i,n=this.slots.length;i=(i+(souris.molette>0?1:-1)+n)%n;souris.molette=0;this.choisir(i)}if(appuyeA('KeyR'))this.recharger();if(GM)this.armer(J);if(appuyeA('KeyX')&&G_P.phase!=='camp')this.appelFoudre(J);if(cl==='a'&&appuyeA('KeyE')&&G_P.phase==='vague'&&!J.saisi&&!J.mort)this.monter(J)}else if(!bot)souris.molette=0;
    for(const s of this.slots){s.rf=max(0,(s.rf||0)-dt);s.c=max(-.05,s.c-dt);s.chaud=max(0,s.chaud-dt*(s===a?.22:.35));s.cul=max(0,s.cul-dt*11);if(s.r>0&&!(s.s.acc&&J.panne)){s.r-=dt*(J.haut?2:1);const u=1-s.r/s.rT;if(s===a||s===this.deux[0]){if(s.f==='chasse'&&u>.16&&!s.jet){s.jet=1;for(let k=0;k<2;k++)this.ejecter(s,J)}if(u>.52&&s.son<1){s.son=1;G_SON?.j(s.f==='chasse'&&SONS.chasse_cartouches?'chasse_cartouches':'chargeur_met',1)}if(u>.84&&s.son<2){s.son=2;G_SON?.j(s.f==='chasse'&&SONS.chasse_ferme?'chasse_ferme':s.f==='carabine'&&SONS.carabine_levier?'carabine_levier':'culasse',.9)}}if(s.r<=0){s.r=0;s.m=s.s.charg}}}
    if(this.laser&&!this.slots.some(s=>s.lance_))this.laser=null;
    if(cl!=='c'){const ok=!J.pilote&&!J.mort&&this.ch<=0&&J.sonne<=0&&!J.rebord&&(G_P.phase==='vague'||G_P.gagne);if(this.paires){for(let k=0;k<2;k++){const s=this.deux[k];if(!s)continue;if(!ok)this.couper(s);s.cote=k;J.main_(k);this.gerer(s,ok&&(k?J.tir2:J.tir),dt,J)}J.main_(this.deux[1]?1:0)}else if(a){if(!ok)this.couper(a);this.gerer(a,ok&&J.tir&&!J.sprint,dt,J)}this.salves(dt,J);
      for(const s of this.slots)if(s.s.tps&&s.m<=0&&s!==a){s.ct-=dt;if(s.ct<=0)this.pret(s)}}
    else if(a){const S=a.s,tir=J.tir&&!J.mort&&this.ch<=0&&J.sonne<=0&&!J.sprint&&J.gren<=.4&&!(J.visG>.1)&&!J.rebord;
      if(a.f==='rotatif'){a.spin=lim(a.spin+dt*((tir||J.vise)&&a.r<=0?2.4:-1.3),0,1);a.ang+=a.spin*dt*31;if(a.spin>.02)G_SON?.boucle('rotatif_moteur',.55*a.spin,.55+.5*a.spin)}
      if(tir&&a.r<=0){
        if(a.m<=0){if(!a.vide){a.vide=1;G_SON?.j('vide',.8)}this.recharger()}
        else if(S.charge){a.ap+=dt;if(a.ap<dt*1.5)G_SON?.j('rail_charge',1);if(a.ap>=S.charge&&a.c<=0){this.tirer(a,J);a.c=1/S.cad;a.ap=-1/S.cad}}
        else if(S.rafale){if(a.c<=0&&!a.ra){a.ra=S.rafale}}
        else if(a.f!=='rotatif'||a.spin>.92){let n=0;while(a.c<=0&&a.m>0&&n++<5){this.tirer(a,J);a.c+=1/S.cad;a.m--;a.nt=(a.nt||0)+1}}
        a.tirait=1;
      }else{if(a.tirait){a.tirait=0;this.finTir(a,J)}if(a.ap>0)a.ap=0;a.vide=0;if(a.m<=0&&a.r<=0&&!J.saisi)this.recharger()}
      if(a.ra&&(this.ch>0||J.sprint||J.sonne>0||J.saisi&&J.saisi.t<.05))a.ra=0;if(a.ra){a.rt=(a.rt||0)-dt;if(a.rt<=0&&a.m>0&&a.r<=0&&!J.mort){this.tirer(a,J);a.m--;a.rt=1/(S.cad*1.5);if(--a.ra<=0){a.ra=0;a.c=2.6/S.cad}}else if(a.m<=0||a.r>0)a.ra=0}
      if(a.f==='flamme'&&a.r<=0&&!J.mort){const b=J.bouche;if(random()<dt*40)G_FX.p(FEU,b.x,b.y,b.z,J.v.x+autour0(.3),.6+J.v.y,J.v.z+autour0(.3),.16,.05,.10,.4,.8,2,1)}
    }
    this.projectiles(dt,J);this.projectiles2(dt,J);this.majFrappes(dt,J);this.bruler(dt,J);this.singularites(dt);if(this.foudre)this.majFoudre(dt,J);this.douilles.maj(dt);
  }
  finTir(a,J){const p=J.p;if(a.f==='rotatif')G_SON?.j('rotatif_arret',.9);else if(a.f==='flamme'||a.f==='bruleur')G_SON?.j('flamme_coupe',.8);if(a.f==='rotatif')G_SON?.j('queue_lourde',.7);a.allume=0}
  // ---------- Un tir
  tirer(a,J){const u=this.auteur;this.auteur=a.id;try{this.tirer_(a,J)}finally{this.auteur=u}}
  tirer_(a,J){
    const S=a.s,f=a.f,b=J.bouche,d=J.camDir,o=T7.copy(J.camPos).addScaledVector(d,J.camD+.45).clone();a.cul=1;a.chaud=min(1,a.chaud+({rotatif:.0042,fusil:.020,pm:.016,riveteuse:.022,pistolet:.05,carabine:.09,chasse:.10,dispersion:.10,flamme:.006}[f]??.14));
    if(S.charge&&!S.tient){a.m--}const CL=J.cl!=='c';if(!CL||f==='rotatif'||f==='bruleur')J.recul(S.recul);if(S.recul>.3&&!CL)J.secouer(min(.55,S.recul*.11));if(!CL&&f!=='flamme'&&f!=='arc'||f==='rotatif')this.flamme(a,J);
    if(J.saisi){const c=J.point,g={rayon:4,bruleur:4,essaim:60,ventouse:45,pistolet:26,fusil:15,pm:11,riveteuse:18,carabine:55,chasse:70,rotatif:5,flamme:4,arc:22,dispersion:60}[f]??100;J.saisi.pv-=g;G_FX.sucs(c.x,c.y,c.z,autour0(.7),.4,autour0(.7),.8,.8);J.sucs=min(1,J.sucs+.05);J.visiere=min(1,J.visiere+.06);if(f==='arc')G_SON?.j('arc',.8);else this.bruit(f,S);G_SON?.j('impact_chair',.7);return}
    if(CL&&this.tirerClasse(a,J,o,d))return;
    if(f==='precision'){J.v.addScaledVector(d,-2.2);G_SON?.j('queue_lourde',.8);apres(.42,()=>{if(this.a===a&&!J.mort){G_SON?.j('precision_verrou',.9);this.ejecter(a,J)}})}if(f==='flamme')return this.jet(a,J);if(f==='arc')return this.eclair(a,J);if(f==='rail')return this.rail(a,J,o,d);
    if(f==='roquette'||f==='trou'){const nS=S.salve||1;for(let q=0;q<nS;q++){const D=J.dirTir.clone();if(nS>1){const u=(q-(nS-1)/2)*.045,x=D.x,z=D.z;D.x=x*cos(u)-z*sin(u);D.z=x*sin(u)+z*cos(u);D.y+=autour0(.010)}this.pr.push({ty:f,p:b.clone().addScaledVector(D,.3),v:D.multiplyScalar(S.vit*(nS>1?hasard(.94,1.06):1)),t:0,S,id:a.id})}J.v.addScaledVector(d,-3);if(f==='trou')G_SON?.j('trou_tir',1);else this.coup('roquette');if(f==='roquette'){const e=T1.copy(J.dirTir).negate();for(let i=0;i<12;i++)G_FX.p(FUMEE,b.x+e.x*1.5,b.y,b.z+e.z*1.5,e.x*hasard(5,16)+autour0(2),e.y*8+autour0(1.5),e.z*hasard(5,16)+autour0(2),hasard(.8,1.8),.3,2,.55,.53,.50,.55,2.4)}return}
    const PLB=f==='dispersion'||f==='chasse',n=S.plomb||1,disp=mix(S.disp,S.dispV,J.zoom)*(J.sol?1:1.4)*(f==='fusil'||f==='pm'?1+a.chaud*1.1:1);let tues=0,touche=0;
    for(let k=0;k<n;k++){const e=disp*sqrt(random()),q=random()*TAU,D=T1.copy(d);T2.set(-cos(J.lacet),0,sin(J.lacet));T3.crossVectors(T2,D);D.addScaledVector(T2,cos(q)*e).addScaledVector(T3,sin(q)*e).normalize();const r=this.balle(o,D.clone(),S,f==='precision'?'precision':PLB?S.bloc?'balle':'plomb':'balle',b,k<5||n===1?S.trait:null,f==='rotatif'?random()<.55:n===1||k%2===0);tues+=r[0];touche+=r[1]}
    this.compter(tues);if(touche)G_HUD?.touche(tues>0);
    if(f==='rotatif'){G_SON?.boucle(a.cote===0?sonOu('rotatif_tir2','rotatif_tir'):'rotatif_tir',1.0);if(random()<.12)G_SON?.j('impact_terre',.2)}else this.bruit(f,S);
    const nb=f==='rotatif'?(random()<.5?1:0):f==='dispersion'?2:f==='precision'||f==='chasse'||f==='riveteuse'||f==='carabine'?0:1;for(let k=0;k<nb;k++)this.ejecter(a,J);if(f==='carabine')apres(.24/S.cad*1.55,()=>{if(this.a===a&&!J.mort){G_SON?.j(SONS.carabine_levier?'carabine_levier':'culasse',.8);this.ejecter(a,J)}});
  }
  // Le coup : la prise, son grave, son echo dehors. Tout passe par le bus des armes, que rien n'ecrase
  coup(n,k=1,h=1){const B=BRUITS[n];G_SON?.tir(n,k===1?B:{...B,g:B.g*k},h*hasard(.97,1.03))}
  bruit(f,S){const B=BRUITS[f];if(!B)return;const n=S.eclat&&f==='pistolet'?'pistolet_lourd':f;G_SON?.tir(n,B,hasard(.97,1.035)*(S.niv>30?.95:1))}
  flamme(a,J){const zo=1-.5*J.zoom,b=J.bouche,d=J.dirTir,f=a.f,g={dispersion:2.1,chasse:2.4,precision:2.6,rail:1.8,roquette:1.6,rotatif:1.15,carabine:1.6,fusil:1.15,pm:.85,riveteuse:.42}[f]??1.05,c=f==='rail'?[.5,1.3,2.8]:f==='trou'?[1.3,.5,2.6]:f==='riveteuse'?[1.1,1.7,2.4]:[2.8,1.35,.38];if(f==='riveteuse')for(let i=0;i<4;i++)G_FX.p(FUMEE,b.x,b.y,b.z,d.x*hasard(4,12)+autour0(1.6),autour0(1.2),d.z*hasard(4,12)+autour0(1.6),hasard(.18,.4),.05,.5,.80,.80,.78,.30,3);
    G_FX.p(ECLAT,b.x+d.x*.12,b.y+d.y*.12,b.z+d.z*.12,J.v.x,J.v.y,J.v.z,.04,.22*g*zo,.44*g*zo,...c,.9-.25*J.zoom);for(let i=0;i<2;i++)G_FX.p(FEU,b.x+d.x*.2,b.y+d.y*.2,b.z+d.z*.2,d.x*hasard(6,15)+J.v.x,d.y*hasard(6,15)+J.v.y,d.z*hasard(6,15)+J.v.z,.075,.09*g*zo,.26*g*zo,...c,.9,2);
    if(random()<(f==='rotatif'?.3:.75))G_FX.p(FUMEE,b.x+d.x*.4,b.y+d.y*.4,b.z+d.z*.4,d.x*hasard(2,6)+autour0(.5),d.y*4+.5,d.z*hasard(2,6)+autour0(.5),hasard(.5,1.2),.09*g,.75*g,.48,.46,.44,.26*min(1.6,g),2.4);if(g>1.5)for(let i=0;i<14;i++)G_FX.p(ETINCELLE,b.x,b.y,b.z,d.x*hasard(10,34)+autour0(6),d.y*20+autour0(6),d.z*hasard(10,34)+autour0(6),hasard(.12,.35),.03,.01,...c,1,3,10,.03);
    G_FX.lumiere(b.x+d.x*.6,b.y+.1,b.z+d.z*.6,f==='rotatif'?30:f==='fusil'||f==='pm'?38:f==='riveteuse'?14:78*g*.7,...(f==='rail'?[.45,.75,1]:f==='trou'?[.75,.4,1]:[1,.60,.28]),f==='fusil'||f==='rotatif'||f==='pm'||f==='riveteuse'?16:26,26)}
  // Une balle, de l'oeil jusqu'a ce qui l'arrete. Renvoie [tues, touches]
  balle(o,d,S,genre,bouche,trait,voir=true,par=null){
    // Tirer sur un geant se remarque, meme de loin
    if(!S.par&&!par&&!(this.tGe>U.temps.value)&&G_GEANTS?.ligne&&G_GEANTS.ligne(o,d,2600)>=0&&rayonSol(o,d,900)>=900){this.tGe=U.temps.value+.6;G_GEANTS.offenser?.();G_HUD?.radio(G_GEANTS.humeur==='vient'?'geant_tir_2':'geant_tir_1')}
    let L=rayonSol(o,d,S.port);const F=G_FORT.rayon(o,d,L),mur=F<L?G_FORT.vise:null;L=min(L,F);const P=S.perce||1,h=G_ESSAIM.ligne(o,d,L,genre==='precision'?.12:.05,P),lo=G_MAREE.ligne(o,d,L,genre==='precision'?.5:.1,P);if(lo.length){for(const [t,i] of lo)h.push([t,-1000-i]);h.sort((u,v)=>u[0]-v[0]);if(h.length>P)h.length=P}let k=0,dg=S.deg*G_P.puissance,fin=L,n=h.length,arret=0;
    for(let q=0;q<h.length;q++){const [t,i]=h[q],x=o.x+d.x*t,y=o.y+d.y*t,z=o.z+d.z*t,dl=genre==='plomb'?dg*(1-.72*rampe(t,15,52)):dg;if(i<=-1000){k+=G_MAREE.blesser(-1000-i,dl,S.par);dg*=.9;if(S.eclat){k+=this.eclat(x,y,z,S);if(P<=3){fin=t;arret=1;break}}continue}
      if(t<260||i<0)this.impact(x,y,z,d,genre);const m=G_ESSAIM.blesser(i,dl,{genre,par:S.par,brise:S.brise,dx:d.x,dy:d.y,dz:d.z,pousse:(S.pousse||6)*(genre==='plomb'?1-.6*rampe(t,8,40):1),sonne:S.cloue,haut:genre==='plomb'||genre==='precision'?6:undefined,...(S.feuB?{feu:S.feuB,feuD:13*S.rel}:null)});k+=m;
      if(S.eclat)k+=this.eclat(x,y,z,S);if(m&&S.rico&&i>=0)k+=this.ricoche(i,x,y,z,S,S.rico);dg*=genre==='precision'?.94:.8;
      // Un colosse arrete tout, sauf ce qui est fait pour le traverser
      if(i<=-10&&P<50){fin=t;arret=1;n=P;break}if(S.eclat&&q>=0&&P<=3){fin=t;arret=1;n=P;break}}
    if(arret)n=P;else     if(n>=P)fin=h[n-1][0];if(n<P&&L<S.port-1){if(S.eclat)k+=this.eclat(o.x+d.x*L,o.y+d.y*L,o.z+d.z*L,S);const x=o.x+d.x*L,y=o.y+d.y*L,z=o.z+d.z*L;if(mur){const [e,c]=mur,ac=e.K?.acier||e.acier;for(let i=0;i<3;i++)G_FX.p(ac?ETINCELLE:FUMEE,x,y,z,-d.x*hasard(1,6)+autour0(3),hasard(0,5),-d.z*hasard(1,6)+autour0(3),ac?.35:hasard(.4,1),ac?.04:.12,ac?.015:.7,...(ac?[3,2,.8]:[.5,.47,.43]),ac?1:.4,ac?1:2.5,ac?14:0,ac?.03:0);if(random()<.5)G_SON?.a(ac?'impact_metal':'impact_beton',x,y,z,.55);if(e.decor){if(S.par!=='tour')G_DECOR.percer(e.decor,dg,x,y,z,d)}else if(e.K)G_FORT.blesserCellule(e,c,dg*.05,d.x*3,0,d.z*3);else if(e.pv<1e8){e.pv-=dg;if(e.pv<=0)G_FORT.sauter(e)}}
      else{for(let i=0;i<3;i++)G_FX.p(FUMEE,x,y+.1,z,autour0(1.2),hasard(1.5,6),autour0(1.2),hasard(.45,1),.10,.7,.33,.27,.20,.6,2,3);G_FX.p(DEBRIS,x,y+.1,z,autour0(4),hasard(3,8),autour0(4),.8,.05,.05,.16,.13,.10,1,.2,20,0,1);if(random()<.35)G_TERRAIN.marques.poser(x,z,.3,.35);if(random()<.4)G_SON?.a('impact_terre',x,y,z,.45)}}
    if(genre==='precision'){const e=T5.copy(o).addScaledVector(d,fin).clone();G_FX.trait(bouche,e,.05,.55,1.6,1.5,1.3);G_FX.balle(bouche,e,trait,.09,1400,60)}else if(trait&&voir)G_FX.balle(bouche,T5.copy(o).addScaledVector(d,fin),trait,genre==='plomb'?.022:.034,520,genre==='plomb'?6:11);return [k,min(n,h.length)];
  }
  // Petite explosion au bout d'une balle : peu d'effets, beaucoup de degats autour
  eclat(x,y,z,S){const R=S.eclat,g=R>4;let k=G_ESSAIM.zone(x,y,z,R,S.deg*(S.eclatD||.55),{par:S.par,pousse:g?22:9,haut:g?9:4,brule:false})+G_MAREE.zone(x,y,z,R,S.deg*.55,{par:S.par});if(g||random()<.6){G_FX.p(ECLAT,x,y,z,0,0,0,.06,.3*R,.9*R,2.8,1.4,.5,.8);G_FX.p(FUMEE,x,y,z,autour0(1),hasard(.5,2),autour0(1),hasard(.6,1.2),.3*R,1.1*R,.22,.20,.18,.5,1.5);for(let q=0;q<(g?14:3);q++)G_FX.p(ETINCELLE,x,y,z,autour0(9),hasard(0,9),autour0(9),.4,.05,.01,3,1.7,.6,1,1,14,.03)}if(g){G_SON?.a('explo_moyenne',x,y,z,1);if(dedans(x,z)&&y<sol(x,z)+2)G_TERRAIN.creuser(x,z,R*.45,R*.13)}else if(random()<.35)G_SON?.a('explo_petite',x,y,z,.5,1.4);return k}
  // La balle qui tue repart vers la bete la plus proche
  ricoche(i,x,y,z,S,n){let k=0,p=new V3(x,y,z),vu=i;for(let q=0;q<n;q++){const j=G_ESSAIM.plusProche(p.x,p.y,p.z,11,b=>b!==vu);if(j<0)break;const c=G_ESSAIM.centre(j,new V3());G_FX.balle(p,c,[2.8,1.9,.7],.03,300,6);const D=T2.copy(c).sub(p).normalize();const m=G_ESSAIM.blesser(j,S.deg,{genre:'balle',dx:D.x,dy:D.y,dz:D.z,pousse:6});k+=m;if(random()<.3)G_SON?.a('ricochet',c.x,c.y,c.z,.4);p=c;vu=j;if(!m)break}return k}
  impact(x,y,z,d,genre){
    for(let i=0;i<4;i++)G_FX.p(GOUTTE,x,y,z,d.x*hasard(-4,9)+autour0(3),hasard(.5,6),d.z*hasard(-4,9)+autour0(3),hasard(.4,.9),hasard(.03,.09),.02,.30,.34,.045,1,.4,20,.03);G_FX.p(FUMEE,x,y,z,-d.x*2+autour0(1),1,-d.z*2+autour0(1),hasard(.2,.45),.10,.65,.26,.29,.06,.55,2.5);
    G_FX.p(ECLAT,x-d.x*.1,y-d.y*.1,z-d.z*.1,0,0,0,.05,.16,.42,1.6,1.4,.5,.5);if(random()<.5)G_FX.p(DEBRIS,x,y,z,-d.x*4+autour0(4),hasard(2,7),-d.z*4+autour0(4),.8,.07,.04,.04,.035,.03,1,.2,20);G_SON?.a(random()<.55?'impact_chitine':'impact_chair',x,y,z,.7);
  }
  ejecter(a,J){const p=T1.copy(M[modA(a.f)].points.ejection||T2.set(-.06,.13,.06)).multiplyScalar(J.ech).applyQuaternion(J.qArme).add(J.pArme),r=T2.set(-1,.35,-.12).applyQuaternion(J.q);this.douilles.ajoute(p.x,p.y,p.z,J.v.x+r.x*hasard(2.4,4.4),J.v.y+hasard(1.6,3.4),J.v.z+r.z*hasard(2.4,4.4),a.f==='canon'?3.4:a.f==='dispersion'||a.f==='chasse'?2.1:a.f==='rotatif'?1.35:a.f==='carabine'?1.2:1)}
  // ---------- Feu
  jet(a,J){
    const S=a.s,b=J.bouche,d=J.dirTir;if(!a.allume){a.allume=1;G_SON?.j('flamme_allume',1)}G_SON?.boucle('flamme',1.0);
    for(let i=0;i<4;i++){const v=hasard(22,36),e=.10;G_FX.p(FEU,b.x+d.x*.2,b.y+d.y*.2,b.z+d.z*.2,d.x*v+autour0(v*e)+J.v.x,d.y*v+autour0(v*e*.7)+.6,d.z*v+autour0(v*e)+J.v.z,hasard(.55,.95),.14,hasard(1.7,3.0),2.7,1.02,.20,.95,.75,-2.4,0,1)}if(random()<.35)G_FX.p(FUMEE,b.x+d.x*hasard(6,18),b.y+d.y*12+1,b.z+d.z*hasard(6,18),d.x*6,hasard(2,5),d.z*6,hasard(1.4,3),.8,3.6,.07,.065,.06,.5,1,-1.2);
    G_FX.lumiere(b.x+d.x*8,b.y+d.y*8+1.4,b.z+d.z*8,105,1,.50,.17,34,9);const L=min(S.port,G_FORT.rayon(b,d,S.port)),mx=b.x+d.x*L*.5,mz=b.z+d.z*L*.5,dt=1/S.cad;let k=0,n=0;
    const li=[];G_ESSAIM.autour(mx,mz,L*.5+3,i=>li.push(i));for(const i of li){const c=G_ESSAIM.centre(i,T1).sub(b),t=c.dot(d);if(t<0||t>L+1.5)continue;const r=sqrt(max(0,c.lengthSq()-t*t))-ESP[fEsp[i]].ra*.8;if(r>.35+t*S.cone)continue;n++;k+=G_ESSAIM.blesser(i,S.deg*dt*G_P.puissance*(random()<.5?2:0),{genre:'feu',feu:5,feuD:12*S.rel,dx:d.x,dz:d.z,pousse:.4})}
    for(let q=0;q<GEANTS.length;q++){const g=GEANTS[q];if(g.vif){const t=g.ligne(b,d,L,1.2);if(t>=0)g.blesser(S.deg*dt*1.5,{genre:'feu'})}}
    this.compter(k);if(n&&random()<.3)G_HUD?.touche(k>0);const s=hasard(.35,1)*L,x=b.x+d.x*s,z=b.z+d.z*s;if(b.y+d.y*s<praticable(x,z)+2.4)this.enflammer(x+autour0(s*.14),z+autour0(s*.14),hasard(1.3,2.3)*(S.nap>2?1.35:1),hasard(2.5,4.5)*(S.nap||1),S.rel);
  }
  enflammer(x,z,r,t,rel=1,par=null){if(!dedans(x,z))return;for(const f of this.feux)if(hypot(f.x-x,f.z-z)<f.r*.7){f.t=min(16,max(f.t,t));f.rel=max(f.rel||1,rel);f.r=min(3.4,f.r+.1);return}if(this.feux.length>=70)this.feux.shift();this.feux.push({x,z,y:praticable(x,z),r,t,e:0,rel,par,id:par&&par!=='poste'?null:this.auteur||this.a?.id});G_TERRAIN.marques.poser(x,z,r*1.3,.95,0,0,0,.9)}
  bruler(dt,J){
    let n=0;for(let k=this.feux.length-1;k>=0;k--){const f=this.feux[k];f.t-=dt;f.e-=dt;n++;const i=min(1,f.t*.7),d=hypot(f.x-J.camPos.x,f.z-J.camPos.z);if(random()<dt*(d<50?26:12)*i){const a=random()*TAU,r=sqrt(random())*f.r;G_FX.p(FEU,f.x+cos(a)*r,f.y+.15,f.z+sin(a)*r,autour0(.4),hasard(1.6,3.8),autour0(.4),hasard(.5,1),.30,hasard(.8,1.5)*i,2.5,.92,.18,.9,.4,-2)}if(random()<dt*2.2)G_FX.p(FUMEE,f.x,f.y+1.4,f.z,autour0(.5),hasard(1.6,3),autour0(.5),hasard(2,4),.5,2.6,.06,.055,.05,.42,.5,-.5);
      if(f.e<0){f.e=.22;f.y=praticable(f.x,f.z);this.auteur=f.id;let q=0;G_ESSAIM.autour(f.x,f.z,f.r+.6,i=>{q+=G_ESSAIM.blesser(i,7*(f.rel||1),{genre:'feu',feu:3.5,feuD:11*(f.rel||1),par:f.par||undefined})});this.auteur=null;this.compter(q);const c=cel4(f.x,f.z);brasier[c]=min(2.5,brasier[c]+.6);G_CADAVRES.bruler(f.x,f.z,f.r+.5,.22);if(hypot(J.p.x-f.x,J.p.z-f.z)<f.r&&abs(J.p.y-f.y)<1.4&&!J.mort&&U.temps.value-(J.bru||0)>.10){/* Plusieurs flammes au meme endroit ne brulent pas plus qu'une */J.bru=U.temps.value;J.user(.06,'feu',.4)}if(random()<.25)G_TERRAIN.marques.poser(f.x,f.z,f.r*1.1,.95,0,0,0,.7*i);G_DECOR?.chauffer(f.x,f.z,f.r+3.5,34)}
      if(f.t<=0)this.feux.splice(k,1)}
    if(n){let b=1e9,m=null;for(const f of this.feux){const d=hypot(f.x-J.p.x,f.z-J.p.z);if(d<b){b=d;m=f}}G_SON?.boucle('feu',min(1,n*.12)/(1+b*.05));if(random()<dt*22&&m)G_FX.lumiere(m.x,m.y+1.2,m.z,60+n*3,1,.5,.16,20,4)}
  }
  // ---------- Foudre en chaine
  eclair(a,J){
    const S=a.s,b=J.bouche,d=J.camDir;let m=-1,best=1e9;{const g=G_ESSAIM.ligne(J.camPos,d,S.port,.5,1);if(g.length&&g[0][1]<=-10){const c=J.camPos.clone().addScaledVector(d,g[0][0]);G_FX.arc(b,c,[.5,1.25,2.8],.09,.15);G_ESSAIM.blesser(g[0][1],S.deg*3,{genre:'arc',dx:d.x,dz:d.z});G_HUD?.touche(false);G_SON?.j('arc',1);return}}G_ESSAIM.autour(J.p.x+d.x*S.port*.5,J.p.z+d.z*S.port*.5,S.port*.55,i=>{const c=G_ESSAIM.centre(i,T1).sub(J.camPos),t=c.dot(d);if(t<J.camD||t>S.port)return;const r=sqrt(max(0,c.lengthSq()-t*t));if(r>1.2+t*.16)return;const s=r*2+t*.35;if(s<best){best=s;m=i}});
    G_SON?.j('arc',1,hasard(.95,1.05));G_FX.lumiere(b.x+d.x,b.y,b.z+d.z,48,.45,.75,1,22,16);G_FX.p(ECLAT,b.x,b.y,b.z,0,0,0,.07,.2,.55,.5,1.2,2.8,1);let p=b.clone();
    if(m<0){let q=J.portee<S.port?J.point.clone():b.clone().addScaledVector(d,18);G_FX.arc(p,q,[.5,1.25,2.8],.05,.12);return}
    const vu=new Set();let k=0,dg=S.deg*G_P.puissance;for(let n=0;n<S.sauts&&m>=0;n++){vu.add(m);const c=G_ESSAIM.centre(m,new V3());G_FX.arc(p,c,[.5,1.25,2.8],n<2?.075:.05,.15);for(let q=0;q<3;q++)G_FX.p(ETINCELLE,c.x,c.y,c.z,autour0(8),hasard(1,8),autour0(8),.35,.04,.015,.8,1.6,3,1,1,14,.03);if(n%3===0)G_FX.lumiere(c.x,c.y+.6,c.z,60,.45,.75,1,16,14);k+=G_ESSAIM.blesser(m,dg,{genre:'arc',sonne:.9,dx:d.x,dz:d.z,pousse:2});dg*=.95;p=c;m=G_ESSAIM.plusProche(c.x,c.y,c.z,S.bond||9.5,i=>!vu.has(i))}
    this.compter(k);G_HUD?.touche(k>0);
  }
  // ---------- Rail : une ligne, et tout ce qui etait dessus
  rail(a,J,o,d){
    const S=a.s,b=J.bouche,L=min(rayonSol(o,d,S.port),S.port),h=G_ESSAIM.ligne(o,d,L,S.large,600),vus=new Set(h.map(e=>e[1]));const loin=new Set();let k=0;for(const [,i] of G_MAREE.ligne(o,d,L,S.large,400)){loin.add(i);k+=G_MAREE.blesser(i,S.deg)}
    // Tir rasant : le rayon ne s'arrete pas au sol, il le laboure
    let L2=0,o2=null,d2=null;if(L<S.port-2){const p=new V3().copy(o).addScaledVector(d,L),n=normaleDe(H,p.x,p.z,new V3(),1.5),g=-d.dot(n);{const ras=g>0&&g<.62,yp=p.y;/* Une levee de terre trop raide pour ricocher : il la creve, a plat, sur quatorze metres */if(ras){d2=d.clone().addScaledVector(n,g+.015).normalize();o2=p.addScaledVector(n,.9);L2=min(S.port-L,g<.30?18+42*(1-g/.30):18*(1-(g-.30)/.36))}else{d2=d.clone().setY(0).normalize();o2=p.setY(yp+1.2);L2=min(S.port-L,14)}/* Il suit le terrain : ce qui se terre dans un cratere, juste derriere le bord, y passe aussi */{const w=hypot(d.x,d.z)||1,ux=d.x/w,uz=d.z/w,F=min(L2,24);for(let t=1;t<F;t+=1.6){const x=o2.x+ux*t,z=o2.z+uz*t,y=sol(x,z);if(y-yp>2.4)break;G_ESSAIM.autour(x,z,S.large+.4,i=>{if(!vus.has(i)&&fEt[i]===1&&abs(fY[i]-y)<2.5){vus.add(i);h.push([L+t,i])}})}}L2=min(L2,rayonSol(o2,d2,L2));for(const e of G_ESSAIM.ligne(o2,d2,L2,S.large,400))if(!vus.has(e[1])){vus.add(e[1]);h.push(e)}for(const [,i] of G_MAREE.ligne(o2,d2,L2,S.large,300))if(!loin.has(i))k+=G_MAREE.blesser(i,S.deg)}}this.coup('rail');G_SON?.j('queue_lourde',1);J.v.addScaledVector(d,-5);J.secouer(.6);const q=T5.copy(o).addScaledVector(d,L).clone();
    G_FX.trait(b,q,.26*S.large,.42,.5,1.3,2.9);G_FX.trait(b,q,.83*S.large,.22,.10,.30,.75);if(L2>1){const f=o2.clone().addScaledVector(d2,L2);G_FX.trait(o2,f,.26*S.large,.42,.5,1.3,2.9);G_FX.trait(o2,f,.83*S.large,.22,.10,.30,.75)}for(let t=1;t<min(L,170);t+=2.1){const x=b.x+d.x*t,y=b.y+d.y*t,z=b.z+d.z*t,w=random()*TAU,e=.35;G_FX.p(FUMEE,x+cos(w)*e,y+sin(w)*e,z,cos(w)*1.4,sin(w)*1.4,autour0(1),hasard(.5,1.4),.14,.9,.55,.70,.85,.35,1.6);if(random()<.4)G_FX.p(ETINCELLE,x,y,z,autour0(7),autour0(6)+2,autour0(7),.45,.045,.01,.7,1.6,3,1,1,9,.03)}
    G_FORT.zone(q.x,q.y,q.z,2.6,420);for(const [t,i] of h)k+=G_ESSAIM.blesser(i,S.deg*G_P.puissance,{genre:'rail',brise:S.brise,dx:d.x+autour0(.4),dy:d.y,dz:d.z+autour0(.4),pousse:20,haut:7});for(const [O,D,N,t0] of [[o,d,L,2],[o2,d2,L2,.5]])for(let t=t0;t<N;t+=1.6){const x=O.x+D.x*t,z=O.z+D.z*t,g=sol(x,z);if(O.y+D.y*t<g+2.4){G_TERRAIN.marques.poser(x,z,1.2,.9,0,0,0,1);if(random()<.45)G_TERRAIN.creuser(x,z,1.3,.35);if(random()<.5)G_FX.poussiere(x,g,z,2.2,3);if(S.sillon&&random()<.5&&t<150)this.enflammer(x,z,2,6,S.rel)}}
    if(L<S.port-2){G_FX.explosion(q.x,q.y,q.z,3.4,'plasma',J.p.distanceTo(q));G_TERRAIN.creuser(q.x,q.z,2.2,.7);G_SON?.a('explo_petite',q.x,q.y,q.z,1)}this.compter(k);G_HUD?.touche(k>0);if(k>=14)G_TEMPS.ralentir(.35,.28);
  }
  // ---------- Grenades, roquettes, obus
  // Grenade : A, clic molette, bouton lateral ou G. Maintenir montre la courbe, relacher lance
  armer(J){const T_=['KeyQ','KeyG','Milieu'],t=T_.some(k=>touches.has(k)),ap=T_.some(appuyeA),re=T_.some(k=>appuis.includes('-'+k));if(ap&&this.grenades<=0){G_SON?.j('ui_refus',.7);if(!J.K.grenades)G_HUD?.dire('Pas de grenades : il te faut une armure à ceinture',2.2)}if(ap&&this.grenades>0&&J.gren<=0){J.visG=.001;G_SON?.j('change',.5,1.3)}if(J.visG>0){if(J.mort||J.saisi){J.visG=0;return}J.visG+=dtG;if(!t||re){J.visG=0;this.lancer(J);return}if(J.visG>.10)this.courbe(J)}}
  depart(J,p=new V3(),v=new V3()){const d=J.camDir;p.copy(J.p).setY(J.p.y+2.1).addScaledVector(d,.8);v.copy(d).multiplyScalar(27).add(T2.set(J.v.x*.5,6,J.v.z*.5));return [p,v]}
  courbe(J){const [p,v]=this.depart(J),q=new V3();let r=null;for(let k=0;k<60;k++){q.copy(p);v.y-=21*.033;p.addScaledVector(v,.033);const d=T4.copy(p).sub(q),L=d.length();d.divideScalar(L);const t=min(G_FORT.rayon(q,d,L),p.y<praticable(p.x,p.z)?L*.5:L+1);if(k%2===0)G_FX.p(HALO,q.x,q.y,q.z,0,0,0,.045,.16+.10*(k/60),.14,1.9,.75,.16,1);if(t<L-1e-4){r=q.addScaledVector(d,t);break}}if(r)G_FX.p(ONDE,r.x,praticable(r.x,r.z)+.15,r.z,0,0,0,.05,6.4,6.4,1.5,.6,.14,.55)}
  lancer(J){if(this.grenades<=0||J.gren>0||J.mort||J.saisi)return;this.grenades--;J.gren=1;const a=this.a;if(a)a.r=0;G_SON?.j('grenade_lance',.9);apres(.15,()=>{if(J.mort||J.saisi)return;const [p,v]=this.depart(J);this.pr.push({ty:'grenade',p,v,t:0,q:new T.Quaternion(),w:T3.set(autour0(9),autour0(9),autour0(9)).clone(),reb:0})})}
  projectiles(dt,J){
    for(let k=this.pr.length-1;k>=0;k--){const o=this.pr[k];o.t+=dt;const p=o.p,av=PRO_A.copy(p).clone();if(o.ty==='grenade'||o.ty==='obus')o.v.y-=(o.ty==='obus'?15:21)*dt;p.addScaledVector(o.v,dt);const d=PRO_D.copy(p).sub(av).clone(),L=d.length()||1e-6;d.divideScalar(L);let fin=o.t>(o.ty==='grenade'?1.55:o.ty==='trou'?2.6:9),t=1e9,bete=false;if(o.S?.grappe&&o.t>.18&&!o.gr){const g=T4.copy(p).addScaledVector(d,44);if(rayonSol(p,d,46)<44||G_ESSAIM.ligne(p,d,40,1.5,1).length||o.t>4.5){o.gr=1;fin=true}}
      {const bo=o.ty==='bolide',h=bo?VIDE:G_ESSAIM.ligne(av,d,L,.25,1),lo=!h.length&&max(abs(p.x),abs(p.z))>G_MAREE.bord&&G_MAREE.viv?G_MAREE.proche(p.x,p.y,p.z,2.2):0;if(bo&&!G_J.mort&&p.distanceTo(T4.copy(G_J.p).setY(G_J.p.y+1.2))<2.2)fin=true;if(lo)fin=true;const tb=h.length?h[0][0]:1e9,td=min(G_FORT.rayon(av,d,L+.05),rayonSol(av,d,L+.05));bete=tb<=td;t=min(tb,td)}
      if(t<=L){if(o.ty==='grenade'&&!bete){const n=normaleDe(HS,p.x,p.z,T3,.5);p.copy(av);const y=praticable(p.x,p.z);if(p.y<y+.1)p.y=y+.1;const vn=o.v.dot(n);if(vn<0)o.v.addScaledVector(n,-1.45*vn);else o.v.multiplyScalar(-.3);o.v.multiplyScalar(.62);o.reb++;if(o.reb<4)G_SON?.a('grenade_rebond',p.x,p.y,p.z,.7);if(o.reb===1)o.t=max(o.t,1.0)}else{p.copy(av).addScaledVector(d,t);fin=true}}
      if(o.ty==='roquette'){this.jA=(this.jA||0)+dt*60;for(let q=0;q<2;q++){const u=random()*L;G_FX.p(FUMEE,p.x-d.x*u,p.y-d.y*u,p.z-d.z*u,autour0(.8),autour0(.8),autour0(.8),hasard(.9,2),.14,1.3,.50,.48,.46,.55,1)}G_FX.p(FEU,p.x-d.x*.4,p.y-d.y*.4,p.z-d.z*.4,o.v.x*.7,o.v.y*.7,o.v.z*.7,.12,.22,.10,2.8,1.3,.4,1);G_FX.p(HALO,p.x,p.y,p.z,o.v.x,o.v.y,o.v.z,.05,1.2,1,.9,.4,.12,1);if(!o.son||o.t>o.son){o.son=o.t+.25;G_FX.lumiere(p.x,p.y,p.z,60,1,.6,.25,20,7)}}
      else if(o.ty==='missile'){o.v.y-=4*dt;for(let q=0;q<2;q++){const u=random()*L;G_FX.p(FUMEE,p.x-d.x*u,p.y-d.y*u,p.z-d.z*u,autour0(.6),autour0(.6),autour0(.6),hasard(.7,1.3),.10,.8,.5,.48,.46,.45,1)}G_FX.p(HALO,p.x,p.y,p.z,o.v.x,o.v.y,o.v.z,.05,.8,.7,1.2,.6,.2,1)}
      else if(o.ty==='bolide'){for(let q=0;q<3;q++){const u=random()*L;G_FX.p(FEU,p.x-d.x*u,p.y-d.y*u,p.z-d.z*u,autour0(1),autour0(1),autour0(1),hasard(.25,.5),1.3,.3,2.8,1.1,.2,.9)}G_FX.p(HALO,p.x,p.y,p.z,o.v.x,o.v.y,o.v.z,.05,4.2,3.6,2.6,1,.16,1);if(!o.son||o.t>o.son){o.son=o.t+.08;G_FX.lumiere(p.x,p.y,p.z,420,1,.5,.14,34,9)}}
      else if(o.ty==='obus'){if(random()<dt*50)G_FX.p(FUMEE,p.x,p.y,p.z,0,0,0,1,.12,.7,.45,.44,.42,.4,1);G_FX.p(HALO,p.x,p.y,p.z,o.v.x,o.v.y,o.v.z,.05,.5,.4,1,.5,.15,1)}
      else if(o.ty==='grenade'){QA.set(o.w.x*dt*.5,o.w.y*dt*.5,o.w.z*dt*.5,1).normalize();o.q.premultiply(QA);if((o.t*8|0)%2===0)G_FX.p(HALO,p.x,p.y+.05,p.z,0,0,0,.05,.35,.3,1.6,.25,.05,1)}
      else if(o.ty==='trou'){for(let q=0;q<2;q++)G_FX.p(HALO,p.x,p.y,p.z,o.v.x,o.v.y,o.v.z,.05,1.6,1.2,.35,.14,.8,1);G_FX.p(ETINCELLE,p.x+autour0(1),p.y+autour0(1),p.z+autour0(1),-o.v.x*.1,0,-o.v.z*.1,.4,.05,.01,1.6,.6,3,1,1,0,.04)}
      if(fin){this.pr.splice(k,1);this.auteur=o.id||null;if(o.ty==='trou')this.ouvrirTrou(p.x,max(p.y,praticable(p.x,p.z)+2.2),p.z,o.S);else if(o.ty==='bolide')this.bolide(p,o);else if(o.gr)this.grapper(p,d,o);else if(o.ty==='obus'||o.ty==='missile')this.explosion(p.x,p.y+.1,p.z,o.R||5.5,o.D||190,{tour:1});else this.explosion(p.x,p.y+.1,p.z,o.ty==='grenade'?5.6:o.S.zone,o.ty==='grenade'?170:o.S.deg,o.S?{brise:o.S.brise}:{});this.auteur=null}}
  }
  // Sept charges qui s'ecartent en tombant
  grapper(p,d,o){const S=o.S;for(let q=0;q<S.grappe;q++){const a=q/S.grappe*TAU+random(),e=q?hasard(5,13):0;this.pr.push({ty:'roquette',p:p.clone(),v:d.clone().multiplyScalar(S.vit*.5).add(T2.set(cos(a)*e*1.5,-8+autour0(4),sin(a)*e*1.5)),t:0,id:o.id,S:{...S,grappe:0}})}G_FX.p(ECLAT,p.x,p.y,p.z,0,0,0,.06,.6,1.6,2.8,1.4,.5,1);G_SON?.a('explo_petite',p.x,p.y,p.z,1,1.3)}
  // Ce que tirent les colosses : cela blesse le joueur, les robots et les murs
  bolide(p,o){const J=G_J,x=p.x,y=p.y,z=p.z,R=o.R,d=hypot(x-J.p.x,y-J.p.y-1,z-J.p.z);G_FX.explosion(x,y+.2,z,R,'feu',d);G_SON?.a('colosse_impact',x,y,z,1.6);if(d<R+1)J.blesser(o.D*(1.15-.6*d/(R+1)),x,z,14,'souffle');J.secouer(min(.8,7/(6+d)));G_FORT.zone(x,y,z,R*.8,[150,215,250][G_P?.d||0]);if(dedans(x,z)){G_TERRAIN.creuser(x,z,R*.5,R*.16);G_TERRAIN.marques.poser(x,z,R*1.1,1,0,0,0,1);this.enflammer(x,z,1.6,3)}G_ESSAIM.zone(x,y,z,R*.7,90*G_ESSAIM.force,{par:'colosse',geants:false});for(const r of G_ROBOTS.L)if(r.a&&r.pv>0&&hypot(r.p.x-x,r.p.z-z)<R+1.6&&y>r.p.y-R&&y<r.p.y+7+R)r.blesser(260);G_TOURS.L.forEach((t,i)=>{if(t.pv>0&&hypot(t.x-x,max(0,abs(t.y+1-y)-1),t.z-z)<R)G_TOURS.blesser(i,260,x,z)});G_DECOR?.zone(x,y,z,R,200)}
  // Une explosion change le monde : terrain, murs, morts, debris, arbres, et celui qui est trop pres
  explosion(x,y,z,R,D,o={}){
    const J=G_J,d=hypot(x-J.p.x,y-J.p.y-1,z-J.p.z),g=praticable(x,z),h=sol(x,z);G_FX.explosion(x,y,z,R,o.ty||'feu',d);let k=G_ESSAIM.zone(x,y,z,R,D*G_P.puissance,{...(o.zone||{}),brise:o.brise,par:o.tour?'tour':undefined});k+=G_MAREE.zone(x,y,z,R,D,{par:o.tour?'tour':undefined});const pres_=dedans(x,z);if(!o.sansFort)G_FORT.zone(x,y,z,R*.72,D*(o.fort??.42));
    if(pres_&&y<h+R*.6){G_TERRAIN.creuser(x,z,R*.50,R*.17);G_TERRAIN.marques.poser(x,z,R*1.15,1,0,0,0,1)}G_CADAVRES.souffler(x,z,R*.95,1);G_DEBRIS.souffler(x,y,z,R*1.2,R*1.9);this.douilles.souffler(x,y,z,R);G_DECOR?.zone(x,y,z,R,D);J.souffle(x,y,z,R*(o.tour?.6:1));if(!o.muet){G_SON?.a(R>11?'explo_grosse':R>6.5?'explo_moyenne':'explo_petite',x,y,z,1.2);if(d>60)G_SON?.a('explo_loin',x,y,z,1);if(d<70)G_SON?.a('gravats',x,y,z,.7);if(d<R*2.2)G_SON?.etouffer(min(1,1.3-d/(R*2.2)))}
    if(random()<.5)this.enflammer(x+autour0(R*.3),z+autour0(R*.3),hasard(1,1.9),hasard(1.5,3.5),1,o.tour?'tour':null);this.compter(k);if(!o.tour&&k)G_HUD?.touche(true);if(k>=22&&!o.tour)G_TEMPS.ralentir(.42,.22);return k;
  }
  // ---------- Singularite
  creerTrou(){const g=new T.SphereGeometry(1,32,20);this.mt=new T.ShaderMaterial({transparent:true,depthWrite:false,depthTest:false,side:T.FrontSide,blending:T.CustomBlending,blendEquation:T.AddEquation,blendSrc:T.OneFactor,blendDst:T.OneMinusSrcAlphaFactor,glslVersion:T.GLSL3,uniforms:{...U,...G_R.zu},vertexShader:'out vec3 n,w;out float z;void main(){vec4 p=modelMatrix*vec4(position,1.);w=p.xyz;n=normalize(mat3(modelMatrix)*normal);vec4 v=viewMatrix*p;z=-v.z;gl_Position=projectionMatrix*v;}',
      fragmentShader:'in vec3 n,w;in float z;uniform sampler2D tP,tBruit;uniform vec4 pj;uniform float temps;layout(location=0) out vec4 S;void main(){float d=texelFetch(tP,ivec2(gl_FragCoord.xy),0).r*2.-1.;if(pj.w/(d+pj.z)<z-1.5)discard;float f=1.-max(0.,dot(normalize(n),normalize(cameraPosition-w)));float b=texture(tBruit,vec2(atan(n.z,n.x)*.6366+temps*.4,n.y*.4)).r;float c=smoothstep(.62,.50,f),r=smoothstep(.45,.72,f)*smoothstep(1.,.80,f);S=vec4(vec3(1.6,.55,3.2)*r*(1.2+2.*b)+vec3(.9,.8,1.)*pow(r,6.)*3.,max(c,.0+r*.4));}'});this.gt=g;const q={vif:0,m:new T.Mesh(g,this.mt)};q.m.renderOrder=7;q.m.visible=false;G_R.fx.add(q.m);this.trous.push(q)}
  ouvrirTrou(x,y,z,S){let q=this.trous.find(t=>!t.vif);if(!q){q={m:new T.Mesh(this.gt,this.mt)};q.m.renderOrder=7;G_R.fx.add(q.m);this.trous.push(q)}Object.assign(q,{vif:1,x,y,z,t:0,S,id:this.auteur});q.m.visible=true;q.m.position.set(x,y,z);G_SON?.a('trou',x,y,z,1.4)}
  singularites(dt){
    for(const q of this.trous){if(!q.vif)continue;q.t+=dt;const {x,y,z,S}=q,R=S.zone*min(1,.4+q.t),fin=q.t>2.35;q.m.scale.setScalar(max(.01,(fin?0:1)*(1.1+1.1*doux(q.t/.5)+.12*sin(q.t*31))));G_ESSAIM.autour(x,z,R,(i,r2)=>{const e=fEsp[i];if(ESP[e].masse>8){fVX[i]+=(x-fX[i])*dt*2.4;fVZ[i]+=(z-fZ[i])*dt*2.4;return}if(random()<dt*(3+q.t*4)){fEt[i]=2;fMode[i]=0;fT[i]=0;fY[i]+=.3;fSon[i]=1}});
      for(let i=0;i<G_ESSAIM.n;i++)if(fEt[i]===2||fEt[i]===3){const a=x-fX[i],b=y-fY[i],c=z-fZ[i],d=hypot(a,b,c);if(d<R*1.1){const q=max(d,.5),f=(60+260/(1+d))*dt/q;fVX[i]+=a*f+c/q*22*dt;fVY[i]+=b*f+24*dt;fVZ[i]+=c*f-a/q*22*dt;const fr=exp(-dt*2.6);fVX[i]*=fr;fVY[i]*=fr;fVZ[i]*=fr}}
      for(let i=0;i<4;i++){const a=random()*TAU,r=hasard(.4,1)*R,e=autour0(.5);G_FX.p(ETINCELLE,x+cos(a)*r,y+e*r*.4,z+sin(a)*r,-cos(a)*r*2.6-sin(a)*8,-e*r,-sin(a)*r*2.6+cos(a)*8,.36,.05,.02,1.5,.6,3,1,0,0,.05)}if(random()<dt*30){const a=random()*TAU,r=R*hasard(.5,1);G_FX.p(FUMEE,x+cos(a)*r,sol(x+cos(a)*r,z+sin(a)*r)+.5,z+sin(a)*r,-cos(a)*r*1.4,3,-sin(a)*r*1.4,.8,1.2,.3,.33,.28,.24,.5,0)}
      if(random()<dt*24)G_FX.lumiere(x,y,z,300,.55,.3,1,34,8);G_SISMIQUE=max(G_SISMIQUE,.8/(1+hypot(G_J.p.x-x,G_J.p.z-z)*.04));
      if(fin){this.auteur=q.id;q.vif=0;q.m.visible=false;let k=0;for(let i=0;i<G_ESSAIM.n;i++)if(fEt[i]===2&&hypot(fX[i]-x,fY[i]-y,fZ[i]-z)<R*.7)k+=G_ESSAIM.blesser(i,1e5,{genre:'souffle',dx:(fX[i]-x)*.2,dz:(fZ[i]-z)*.2,pousse:26,haut:14});this.compter(k);G_SON?.a('trou_implose',x,y,z,1.5);this.explosion(x,sol(x,z)+1,z,S.zone*.74,S.deg,{ty:'trou',muet:1});this.secT=1;this.auteur=null}}
  }
  // ---------- La Foudre : une frappe venue du ciel, que le regard promene
  creerFoudre(){const g=new T.CylinderGeometry(1,1,1,40,1,true);g.translate(0,.5,0);this.mf=new T.ShaderMaterial({transparent:true,depthWrite:false,depthTest:false,side:T.DoubleSide,blending:T.CustomBlending,blendEquation:T.AddEquation,blendSrc:T.OneFactor,blendDst:T.OneFactor,glslVersion:T.GLSL3,uniforms:{...U,...G_R.zu,f:{value:0}},vertexShader:'out vec2 q;out vec3 n,w;out float z;void main(){q=uv;vec4 p=modelMatrix*vec4(position,1.);w=p.xyz;n=normalize(vec3(position.x,0.,position.z));vec4 v=viewMatrix*p;z=-v.z;gl_Position=projectionMatrix*v;}',
      fragmentShader:'in vec2 q;in vec3 n,w;in float z;uniform sampler2D tP,tBruit;uniform vec4 pj;uniform float temps,f;layout(location=0) out vec4 S;void main(){float d=texelFetch(tP,ivec2(gl_FragCoord.xy),0).r*2.-1.;if(pj.w/(d+pj.z)<z-.5)discard;vec3 v=normalize(cameraPosition-w);v.y=0.;float a=abs(dot(n,normalize(v)));float b=texture(tBruit,vec2(q.x*4.,w.y*.012+temps*2.6)).r*.6+texture(tBruit,vec2(q.x*9.,w.y*.03+temps*4.1)).g*.4;float c=pow(a,2.4);S=vec4((vec3(1.7,.62,.16)*c*(.5+1.6*b)+vec3(1.5,1.25,.9)*pow(a,9.)*2.6)*f*smoothstep(1.,.55,q.y),0.);}'});this.fms=[0,1,2].map(()=>{const m=new T.Mesh(g,this.mf);m.frustumCulled=false;m.renderOrder=6;m.visible=false;G_R.fx.add(m);return m})}
  // Place les rayons : un seul au centre, ou trois qui tournent autour
  rayons_(F,y,w){const n=F.n||1;this.fms.forEach((m,i)=>{m.visible=i<n;if(i>=n)return;const a=i/n*TAU+F.t*1.5,r=n>1?9.5:0;m.position.set(F.p.x+cos(a)*r,y,F.p.z+sin(a)*r);m.scale.set(w,600,w)})}
  appelFoudre(J){if(this.charge<1||this.foudre||J.mort||J.saisi){if(this.charge<1&&!this.foudre)G_SON?.j('ui_refus',.7);return}this.charge=0;this.foudre={t:-1.7,p:J.point.clone(),e:0,c:0,k:0,id:this.a?.id};G_SON?.j('foudre_appel',1.1);G_HUD?.alerte('foudre',60);G_HUD?.dire('Foudre en approche',1.6)}
  majFoudre(dt,J){
    const F=this.foudre;F.t+=dt;this.auteur=F.id;const p=F.p,c=T1.copy(J.point);const dd=hypot(c.x-p.x,c.z-p.z),v=min(dd,(F.t<0?70:34)*dt);if(dd>.01){p.x+=(c.x-p.x)/dd*v;p.z+=(c.z-p.z)/dd*v}{const a=p.x-J.p.x,b=p.z-J.p.z,h=hypot(a,b)||1,mi=F.n>1?25:14;if(h<mi){p.x=J.p.x+a/h*mi;p.z=J.p.z+b/h*mi}}p.y=praticable(p.x,p.z);
    if(F.t<0){const u=1+F.t/1.7;for(let i=0;i<3;i++){const a=i/3*TAU+U.temps.value*3,r=7*(1.6-u);G_FX.p(HALO,p.x+cos(a)*r,p.y+.4,p.z+sin(a)*r,0,0,0,.06,1.1,1,2.4,.5,.1,1)}this.rayons_(F,p.y-1,.18);this.mf.uniforms.f.value=.6*u;this.auteur=null;return}
    const D=5.8,f=min(1,F.t*7)*(F.t>D?max(0,1-(F.t-D)*4):1),R=F.R||8.8;if(!F.on){F.on=1;J.secouer(1.1);G_FX.sec=1.2;G_FX.explosion(p.x,p.y+.5,p.z,10,'feu',J.p.distanceTo(p));G_SON?.etouffer(.5)}const w=4.2*f*(1+.05*sin(F.t*71));this.rayons_(F,p.y-3,F.n>1?w*.72:w);this.mf.uniforms.f.value=f*1.15;const d=hypot(p.x-J.p.x,p.z-J.p.z);G_SON?.boucle('foudre',1.5/(1+d*.012));G_FX.sec=max(G_FX.sec,.75*f/(1+d*.022));G_SISMIQUE=max(G_SISMIQUE,f);let dr=d-R*1.1;if(F.n>1){dr=1e9;for(let i=0;i<F.n;i++){const a=i/F.n*TAU+F.t*1.5;dr=min(dr,hypot(p.x+cos(a)*9.5-J.p.x,p.z+sin(a)*9.5-J.p.z)-7)}}if(dr<0)J.user(dt*1.6,'foudre',1)
    F.e-=dt;F.c-=dt;if(F.e<0){F.e=.07;G_FX.lumiere(p.x,p.y+5,p.z,2600*f,1,.62,.30,95,9);const k=G_ESSAIM.zone(p.x,p.y+1,p.z,R,(F.D||190)*G_P.puissance,{pousse:24,haut:13,brule:true,feu:3})+G_MAREE.zone(p.x,p.y+1,p.z,R*1.2,900);F.k+=k;G_FORT.zone(p.x,p.y+1,p.z,4.6,60);G_DECOR?.zone(p.x,p.y,p.z,R,300);G_CADAVRES.souffler(p.x,p.z,R,.8);for(let i=0;i<7;i++){const a=random()*TAU,v=hasard(6,26);G_FX.p(FEU,p.x+cos(a)*2,p.y+.5,p.z+sin(a)*2,cos(a)*v,hasard(2,12),sin(a)*v,hasard(.4,.8),1,hasard(2.4,4.4),2.7,1.0,.24,.9,2,-1);G_FX.p(DEBRIS,p.x,p.y+1,p.z,cos(a)*v,hasard(12,28),sin(a)*v,hasard(1.4,2.6),hasard(.1,.35),.1,.11,.09,.07,1,.1,23,0,1)}G_FX.p(FUMEE,p.x+autour0(3),p.y+2,p.z+autour0(3),autour0(6),hasard(6,14),autour0(6),hasard(2.5,5),2,8,.10,.09,.08,.7,.7)}
    if(F.c<0){F.c=.06;if(dedans(p.x,p.z))G_TERRAIN.creuser(p.x,p.z,3.9,.34);G_TERRAIN.marques.poser(p.x,p.z,6.4,1,0,0,0,1)}this.auteur=null;if(F.t>D+.25){this.foudre=null;for(const m of this.fms)m.visible=false;G_SON?.j('foudre_fin',1);G_HUD?.dire(nb(F.k)+' d’un seul coup',2.2);if(random()<2)for(let i=0;i<6;i++)this.enflammer(p.x+autour0(6),p.z+autour0(6),2.2,6)}
  }
  dessiner(){
    for(const f in this.lots)this.lots[f].debut();const a=this.a,J=G_J,vu=!J.cache&&!J.pilote&&!(J.mort>1.4);if(vu&&this.paires){for(let k=0;k<2;k++){const s=this.deux[k];if(s)this.dessinerArme(s,J.mains[k].pArme,J.mains[k].qArme,k,J)}}else if(vu&&a&&J.cl!=='c')this.dessinerArme(a,J.pArme,J.qArme,0,J);else if(a&&vu){const L=this.lots[modA(a.f)],P=this.poses[modA(a.f)][0].repos(),o=P.o.i,S=a.s,ra=a.r>0?1-a.r/a.rT:0;if(o.culasse!==undefined){if(a.f==='precision'){ // Verrou : le levier se leve, la culasse recule puis revient, le levier se rabat
        const v=a.r>0?rampe(ra,.76,.80)*(1-rampe(ra,.93,.97)):a.c>0?(u=>rampe(u,.36,.46)*(1-rampe(u,.80,.90)))(1-a.c*S.cad):0,l=a.r>0?rampe(ra,.70,.76)*(1-rampe(ra,.96,1)):a.c>0?(u=>rampe(u,.26,.36)*(1-rampe(u,.90,.99)))(1-a.c*S.cad):0;P.d[o.culasse].set(0,0,-.135*v);if(o.levier!==undefined)P.tourne('levier',0,0,-1.05*l)}else if(a.f==='carabine'){const u=a.r>0?lim((ra-.80)/.18,0,1):a.c>0?1-a.c*S.cad:1,l=rampe(u,.12,.40)*(1-rampe(u,.58,.92));P.tourne('levier',-.96*l);P.d[o.culasse].set(0,0,-.09*l)}/* Les chiens s'abattent au tir, et se rearment canons refermes */else if(a.f==='chasse')P.tourne('culasse',.84*(a.r>0?1-rampe(ra,.88,.97):a.m<=0?1:min(1,a.cul*1.5)));else P.d[o.culasse].set(0,0,-.085*(a.cul>0?sin(PI*min(1,a.cul)):0)-(ra>.8&&ra<.95?.09:0))}if(o.canons!==undefined)a.f==='rotatif'?P.tourne('canons',0,0,a.ang):a.f==='chasse'?P.tourne('canons',ra>0?.80*rampe(ra,.03,.14)*(1-rampe(ra,.78,.88)):0):P.d[o.canons].set(0,0,-.05*a.cul);if(a.f==='riveteuse'&&o.chargeur!==undefined){a.tb=(a.tb||0)+(((a.nt||0)*PI/6)-(a.tb||0))*.35;P.tourne('chargeur',0,0,a.tb)}if(o.chargeur!==undefined&&ra>0){const u=ra<.5?doux((ra-.12)/.16):1-doux((ra-.46)/.10);P.d[o.chargeur].set(a.f==='pm'?.50*u:0,a.f==='pm'?-.10*u:a.f==='chasse'?0:-.55*u,(a.f==='chasse'?-.11:-.05)*u);P.e[o.chargeur]=u>.98?0:1}else if(o.chargeur!==undefined)P.e[o.chargeur]=1;if(o.levier!==undefined&&a.f!=='precision'&&a.f!=='carabine')P.tourne('levier',ra>.82&&ra<.98?-.5*sin(PI*(ra-.82)/.16):0);
      P.calcul().ecrire();const lu=a.f==='precision'?.5:a.f==='rail'?max(.25,a.ap/(S.charge||1)):a.f==='trou'?1:a.f==='arc'?.6+.4*random():a.f==='flamme'?.8:.5;L.ajoute(J.pArme.x,J.pArme.y,J.pArme.z,1,J.qArme,P.ligne,a.r>0?0:a.m/S.charg,a.chaud**1.4,lu,...(a.f==='trou'?[1.2,.45,2.6]:a.f==='flamme'?[2.2,.8,.2]:[.4,1.2,2.6]),0)}
    for(const f in this.lots)this.lots[f].fin();for(const k in this.lp)this.lp[k].debut();if(this.lp.grenade)for(const o of this.pr)if(o.ty==='grenade')this.lp.grenade.ajoute(o.p.x,o.p.y,o.p.z,1.15,o.q.x,o.q.y,o.q.z,o.q.w,16777215,0,.5,-1,0,0,0,2);for(const k in this.lp)this.lp[k].fin();this.dessinerClasse();this.douilles.dessiner();
  }
}
// Pour chaque famille : force du coup, grave ajoute (nul : les prises de la 6.0 ont deja leur coup de poing), echo et sa force, combien le reste du monde s'efface
const BRUITS={pistolet:{g:1,q:'queue_legere',qv:.45,b:.72},carabine:{g:1.05,q:'queue_lourde',qv:.55,b:.60},chasse:{g:1.1,q:'queue_lourde',qv:.75,b:.45},riveteuse:{g:.95,b:.80},pm:{g:.9,q:'queue_legere',qv:.16,b:.80},fusil:{g:1,q:'queue_legere',qv:.26,b:.74},precision:{g:1.1,q:'queue_lourde',qv:.8,b:.42},dispersion:{g:1.1,q:'queue_lourde',qv:.6,b:.45},canon:{g:1.5,q:'queue_lourde',qv:.8,b:.38},roquette:{g:1,q:'queue_lourde',qv:.6,b:.42},rail:{g:1.1,q:'queue_lourde',qv:.9,b:.38},lance:{g:1,b:.62},essaim:{g:1.6,q:'queue_legere',qv:.2,b:.68},plasma:{g:1,q:'queue_legere',qv:.35,b:.55},pieu:{g:1.4,q:'queue_legere',qv:.4,b:.45},masse:{g:1.5,q:'queue_lourde',qv:.7,b:.38}};
// ---------- Douilles : du laiton qui saute, rebondit, et tapisse le sol
const NDO=1600;
class Douilles{
  constructor(scene,ombres){
    const g=new T.CylinderGeometry(.013,.015,.085,7,1);g.rotateX(PI/2);const L={index:g.index,a:{position:g.attributes.position,normal:g.attributes.normal}};this.l=new LotBase(L,NDO,8,['iA','iB']);const r=matiere({nom:'douille',vs:GLSL_Q+'in vec4 iA,iB;',vp:'gP=tq(iB,position*iA.w)+iA.xyz;gN=normalize(tq(iB,normal));',fm:'alb=vec3(.78,.50,.17);met=.95;rug=.30;'});this.l.monter(scene,r.m,ombres,r.pro,1);
    const f=()=>new Float32Array(NDO);for(const k of ['x','y','z','vx','vy','vz','wx','wy','wz','s'])this[k]=f();this.q=new Float32Array(NDO*4);this.a=new Uint8Array(NDO);this.k=0;this.n=0}
  ajoute(x,y,z,vx,vy,vz,s=1){const i=this.k;this.k=(this.k+1)%NDO;this.n=max(this.n,i+1);this.x[i]=x;this.y[i]=y;this.z[i]=z;this.vx[i]=vx;this.vy[i]=vy;this.vz[i]=vz;this.wx[i]=autour0(22);this.wy[i]=autour0(22);this.wz[i]=autour0(22);this.s[i]=s;QA.setFromEuler(EUL.set(random()*6,random()*6,0));this.q.set([QA.x,QA.y,QA.z,QA.w],i*4);this.a[i]=3}
  maj(dt){for(let i=0;i<this.n;i++){if(this.a[i]<2)continue;this.vy[i]-=16*dt;const x=this.x[i]+=this.vx[i]*dt,z=this.z[i]+=this.vz[i]*dt;this.y[i]+=this.vy[i]*dt;const o=i*4;QA.set(this.q[o],this.q[o+1],this.q[o+2],this.q[o+3]);QB.set(this.wx[i]*dt*.5,this.wy[i]*dt*.5,this.wz[i]*dt*.5,1).normalize();QA.premultiply(QB);this.q[o]=QA.x;this.q[o+1]=QA.y;this.q[o+2]=QA.z;this.q[o+3]=QA.w;const g=praticable(x,z)+.02;if(this.y[i]<g){this.y[i]=g;const li=LISSE[icm(x,z)];if(this.a[i]===3&&random()<.5)G_SON?.a(li?'douille_beton':'douille_terre',x,g,z,.22);if(this.vy[i]<-1.6){this.a[i]=2;this.vy[i]*=li?-.42:-.2;this.vx[i]*=li?.6:.35;this.vz[i]*=li?.6:.35;this.wx[i]*=.6;this.wz[i]*=.6}else{this.a[i]=1;const n=normaleDe(HS,x,z,T1,.4);QA.setFromUnitVectors(HAUT,n);QB.setFromAxisAngle(HAUT,random()*TAU);QA.multiply(QB);this.q.set([QA.x,QA.y,QA.z,QA.w],o)}}}}
  souffler(x,y,z,R){for(let i=0;i<this.n;i++)if(this.a[i]&&hypot(this.x[i]-x,this.y[i]-y,this.z[i]-z)<R){const a=random()*TAU;this.vx[i]=cos(a)*hasard(3,14);this.vz[i]=sin(a)*hasard(3,14);this.vy[i]=hasard(4,14);this.a[i]=2}}
  dessiner(){const L=this.l,c=G_R.cam.position,t=L.t;L.debut();for(let i=0;i<this.n;i++){if(!this.a[i])continue;const d=(this.x[i]-c.x)**2+(this.z[i]-c.z)**2;if(d>1600)continue;const o=L.k++*8,q=i*4;t[o]=this.x[i];t[o+1]=this.y[i];t[o+2]=this.z[i];t[o+3]=this.s[i];t[o+4]=this.q[q];t[o+5]=this.q[q+1];t[o+6]=this.q[q+2];t[o+7]=this.q[q+3]}L.fin()}
}
let G_DECOR=null;

// ===== 86-classes-armes.js
// Les armes de la Crecerelle, du Foreur et du Convoyeur, et tout ce que ce dernier fait venir du ciel.
// L'arsenal commun (balles, explosions, feu, arcs) est dans 85. Ici : la charge en tenant, les deux bras, le bouclier, les appels.
const MODF={missiles:'roquette',bruleur:'flamme',appui:'balise',poste:'balise',fumigene:'balise',bombardier:'balise',guide:'balise',satellite:'balise',soin:'balise',marcheur:'balise',noyau:'lance'},modA=f=>'arme_'+(MODF[f]||f),
sonOu=(n,r)=>SONS[n]?n:r,VIOLET=[1.25,.62,2.9],CYAN=[.5,1.25,2.8],P2A=new V3(),P2B=new V3(),P2C=new V3();
Object.assign(Arsenal.prototype,{
  // ---------- S'equiper. L : [id, etoiles] ou null, par emplacement
  faire(id,e={},cap=null){const A=PAR_ID[id],S=valeurs(A,e,cap),o={f:A.f,id,s:S,m:S.charg,r:0,rT:1,c:0,chaud:0,spin:0,ang:0,cul:0,ap:0,ct:0,cr:0};if(S.appel){o.m=S.vehicule?0:1;o.cr=S.cr?S.cr*(S.vehicule?.5:1):0}if(A.f==='bouclier'){o.du=S.dur;o.fond=0;o.tl=0}return o},
  armer_(L,cap){const cl=G_J.cl,f=q=>q?this.faire(q[0],q[1],cap):null;Object.assign(this,{slots:[],deux:[null,null],paires:null,ip:0,i:0,noyau:null,veh:null,blocs:0,soins:0,usage:{},auteur:null,charge:0,grT:0,ch:0});this.vents.length=this.pr2.length=this.frappes.length=this.soignes.length=0;
    if(cl==='f'){const S=[0,1,2,3].map(i=>f(L[i]));this.paires=[[S[0],S[1]],[S[2],S[3]]];this.slots=S.filter(Boolean);if(!S[0]&&!S[1])this.ip=1;this.deux=this.paires[this.ip]}
    else for(const q of L){const s=f(q);if(!s)continue;const F=FAM[s.f];if(F.passif)this.noyau=s;else{if(F.vehicule)this.veh=s;this.slots.push(s)}}
    this.grenades=G_J.K.grenades;G_J.reacteur(this.noyau?.s)},
  paire(i){if(!this.paires||i===this.ip||!this.paires[i][0]&&!this.paires[i][1]||G_J.mort||G_J.saisi)return;this.ip=i;this.deux=this.paires[i];this.ch=.5;for(const s of this.slots){s.spin=0;s.ap=0;s.leve=0}G_SON?.j('change',1,.8)},
  remplir(){for(const s of this.slots){s.r=0;if(s.s.appel){if(!s.s.vehicule){s.m=1;s.cr=s.s.cr||0;s.ct=0}}else s.m=s.s.charg;if(s.f==='bouclier'){s.du=s.s.dur;s.fond=0}}this.grenades=G_J.K.grenades;G_J.en=G_J.enM;G_J.panne=0},
  // Chaque mort, d'ou qu'elle vienne, paie les appels
  crediter(n){if(G_J.cl!=='a')return;for(const s of this.slots){const c=s.s.cr;if(!c||s.m>0||s.cr>=c)continue;s.cr=min(c,s.cr+n);if(s.cr>=c)this.pret(s)}},
  pret(s){s.m=1;s.ct=0;G_SON?.j(sonOu('appel_pret','grenade_prete'),.8);G_HUD?.dire(s.s.nom+' : prêt',1.5)},
  consommer(a){a.m=0;a.cr=0;a.ct=a.s.tps||0;if(!a.s.cr&&!a.s.tps)a.m=1},
  // Le jeu reprend la main (construction, rebord, fin de vague) : la charge en cours est perdue, rien ne part
  couper(a){if(a.s.tient||a.f==='guide')a.ap=0;a.deb=null},
  // Une salve commandee continue, meme si l'on change d'appel
  salves(dt,J){for(const a of this.slots){if(!a.lance_)continue;const S=a.s;a.lt-=dt;if(a.lt<=0){a.lt=.24;a.lance_--;this.frappes.push({ty:'missile',t:0,S,id:a.id,p:new V3(J.p.x+autour0(90)-60,Y0+230,J.p.z+autour0(90)+60),v:new V3(0,-60,0),c:(this.laser||J.point).clone()});if(!a.lance_)a.app=true}}},
  // ---------- La detente, pour une arme et une main
  gerer(a,tir,dt,J){
    const S=a.s,f=a.f;if(f==='bouclier'){this.bouclier(a,tir,dt,J);return}if(S.appel){this.appeler(a,tir,dt,J);return}
    // En panne, rien de ce qui puise dans la jauge ne part
    if(S.cout&&!S.acc&&J.panne){if(tir&&!a.vide){a.vide=1;G_SON?.j('ui_refus',.7)}if(!tir)a.vide=0;a.ap=0;return}
    if(S.tient){const pret=a.c<=0;if(tir&&pret){if(!a.ap){a.ap=1e-4;G_SON?.j(f==='masse'?sonOu('masse_leve','armure'):'rail_charge',.8,f==='masse'?1:1.25)}if(a.ap<S.charge){const q=min(dt,S.charge-a.ap);a.ap+=q;if(S.cout&&!J.depenser(S.cout*q/S.charge))tir=false}this.lueurCharge(a,J)}if(!tir&&a.ap>0){const u=min(1,a.ap/S.charge);a.ap=0;if(pret&&u>.12){a.u=u;this.tirer(a,J);a.c=1/S.cad}}return}
    if(f==='rotatif'){a.spin=lim(a.spin+dt*(tir&&a.r<=0?2.4:-1.3),0,1);a.ang+=a.spin*dt*31;if(a.spin>.02)G_SON?.boucle('rotatif_moteur',.45*a.spin,.55+.5*a.spin)}
    if(tir&&a.r<=0){a.tirait=1;
      if(S.melee){if(a.c<=0){this.tirer(a,J);a.c=1/S.cad}}
      else if(S.cout&&!S.acc){if(a.c<=0&&J.depenser(S.cout)){this.tirer(a,J);a.c=1/S.cad}}
      else if(a.m<=0){if(!a.vide){a.vide=1;G_SON?.j('vide',.8)}this.recharge(a,J)}
      else if(f!=='rotatif'||a.spin>.92){let n=0;while(a.c<=0&&a.m>0&&n++<5){this.tirer(a,J);a.c+=1/S.cad;a.m--;a.nt=(a.nt||0)+1}}
    }else{if(a.tirait){a.tirait=0;this.finTir(a,J)}a.vide=0;if(a.m<=0&&a.r<=0&&!S.melee&&!(S.cout&&!S.acc))this.recharge(a,J)}
  },
  // Une arme a accumulateur se recharge en puisant dans la jauge
  recharge(a,J){const S=a.s;if(!a||a.r>0||a.m>=S.charg||S.melee||S.appel||S.cout&&!S.acc||J.saisi)return;if(S.acc&&(J.cl==='v'&&(J.panne||J.en<S.cout)||!J.depenser(S.cout))){if(!(a.rf>0)){a.rf=.6;G_SON?.j('ui_refus',.5)}return}a.r=a.rT=S.rech;a.son=0;a.jet=0;G_SON?.j('chargeur_sort',.9)},
  lueurCharge(a,J){const b=J.bouche,u=min(1,a.ap/a.s.charge),c=a.f==='masse'?[2.6,1.2,.3]:a.f==='plasma'?VIOLET:CYAN;G_FX.p(HALO,b.x,b.y,b.z,J.v.x,J.v.y,J.v.z,.05,.25+.9*u*u*(a.f==='plasma'?1.7:1),.2,...c.map(v=>v*(.3+u)),1);if(random()<dtG*50*u){const q=random()*TAU,r=1.1*(1.2-u);G_FX.p(ETINCELLE,b.x+cos(q)*r,b.y+autour0(r),b.z+sin(q)*r,-cos(q)*r*5,0,-sin(q)*r*5,.2,.03,.01,...c.map(v=>v*1.2),1,0,0,.05)}if(u>=1&&random()<dtG*14)G_FX.lumiere(b.x,b.y,b.z,26,min(1,c[0]),min(1,c[1]),min(1,c[2]),9,14)},
  // ---------- Un tir des trois classes. Renvoie vrai s'il est traite ici
  tirerClasse(a,J,o,d){const f=a.f,m={lance:'lance_',rayon:'rayon_',essaim:'essaim_',plasma:'plasma_',pieu:'pieu_',masse:'masse_',canon:'canon_',mortier:'mortier_',missiles:'missiles_',ventouse:'ventouse_'}[f];if(m){this[m](a,J,o,d);return true}if(f==='bruleur'){this.jet(a,J);return true}return false},
  lance_(a,J,o,d0){const S=a.s,u=a.u??1,b=J.bouche.clone(),n=S.lames||1;let tu=0,to=0;for(let q=0;q<n;q++){const d=d0.clone();if(n>1){const w=(q-(n-1)/2)*.06,x=d.x,z=d.z;d.x=x*cos(w)-z*sin(w);d.z=x*sin(w)+z*cos(w)}const L=min(rayonSol(o,d,S.port),G_FORT.rayon(o,d,S.port)),h=G_ESSAIM.ligne(o,d,L,.55,S.perce);let dg=S.deg*u**1.4*G_P.puissance,fin=L;
      for(const [t,i] of h){const k=1-(1-(S.fin||.2))*rampe(t,8,S.port),x=o.x+d.x*t,y=o.y+d.y*t,z=o.z+d.z*t;this.impact(x,y,z,d,'precision');tu+=G_ESSAIM.blesser(i,dg*k,{genre:'rail',brise:S.brise,dx:d.x,dy:d.y,dz:d.z,pousse:S.pousse*k,haut:6});to++;dg*=.92;if(i<=-10&&S.perce<12){fin=t;break}}if(h.length>=S.perce)fin=min(fin,h[h.length-1][0]);const e=P2A.copy(o).addScaledVector(d,fin);G_FX.trait(b,e,.15*(.6+u*.6),.20,...VIOLET);G_FX.trait(b,e,.55*(.5+u*.5),.13,.40,.16,.95);G_FX.lier(2);for(let t=1.5;t<fin;t+=2.2)G_FX.p(ETINCELLE,b.x+(e.x-b.x)*t/fin,b.y+(e.y-b.y)*t/fin,b.z+(e.z-b.z)*t/fin,autour0(5),autour0(4)+1,autour0(5),.35,.04,.01,1.7,.9,3.2,1,1,8,.03);if(fin<S.port-1&&!h.length)for(let k=0;k<6;k++)G_FX.p(ETINCELLE,e.x,e.y,e.z,autour0(7),hasard(1,7),autour0(7),.4,.05,.01,1.7,.9,3.2,1,1,14,.03)}
    G_FX.lumiere(b.x+d0.x*3,b.y+d0.y*3,b.z+d0.z*3,150*u,.6,.35,1,22,14);this.coup('lance',.75+.25*u);J.v.addScaledVector(d0,-2.4*u);J.recul(S.recul*u);J.secouer(.22*u);if(to)G_HUD?.touche(tu>0)},
  rayon_(a,J,o,d){const S=a.s,b=J.bouche,L=min(rayonSol(o,d,S.port),G_FORT.rayon(o,d,S.port)),h=G_ESSAIM.ligne(o,d,L,.12,S.perce);let fin=L,tu=0;for(const [t,i] of h){const k=1-(1-(S.fin||.5))*rampe(t,30,S.port);tu+=G_ESSAIM.blesser(i,S.deg*k*G_P.puissance,{genre:'feu',feu:1.2,feuD:6*S.rel,dx:d.x,dz:d.z,pousse:.5});if(random()<.4)G_FX.p(FUMEE,o.x+d.x*t,o.y+d.y*t,o.z+d.z*t,autour0(1),2,autour0(1),.5,.1,.7,.25,.22,.2,.4,2)}if(h.length>=S.perce)fin=h[h.length-1][0];const e=P2A.copy(o).addScaledVector(d,fin);G_FX.trait(b,e,.055,.07,...CYAN);G_FX.trait(b,e,.19,.06,.16,.40,.85);G_FX.lier(2);if(random()<.5){G_FX.p(ETINCELLE,e.x,e.y,e.z,autour0(5),hasard(0,5),autour0(5),.3,.03,.01,1,2.2,3.4,1,1,12,.03);if(dedans(e.x,e.z)&&fin===L)G_TERRAIN.marques.poser(e.x,e.z,.35,.7,0,0,0,.7)}if(random()<.3)G_FX.lumiere(e.x,e.y+.3,e.z,34,.4,.75,1,10,16);G_SON?.boucle(sonOu('rayon','foudre'),SONS.rayon?2:.35,SONS.rayon?1:2);J.kick=max(J.kick,.12);if(h.length)G_HUD?.touche(tu>0)},
  // Les cibles devant soi, de la plus centrale a la plus ecartee
  viser_(J,n,port,an=.46){const L=[],o=J.camPos,d=J.camDir;G_ESSAIM.autour(J.p.x+d.x*port*.5,J.p.z+d.z*port*.5,port*.62,i=>{const c=G_ESSAIM.centre(i,P2B).sub(o),l=c.length(),k=Math.acos(lim(c.dot(d)/l,-1,1));if(k<an&&l<port)L.push([k*60+l*.25+(fEsp[i]===1?-12:0),i,fGen[i]])});for(let q=0;q<GEANTS.length;q++){const g=GEANTS[q];if(!g.vif||g.fige)continue;const c=g.centre(P2B).clone().sub(o),l=c.length();if(Math.acos(lim(c.dot(d)/l,-1,1))<an&&l<port*2)L.push([-20,-10-q,undefined])}L.sort((a,b)=>a[0]-b[0]);return L.slice(0,n)},
  essaim_(a,J){const S=a.s,C=this.viser_(J,S.verrou,S.port),b=J.bouche,d=J.camDir,n=S.verrou;for(let q=0;q<n;q++){const c=C.length?C[q%C.length]:null,w=q/n*TAU,e=.35+.25*random();this.pr2.push({ty:'trait',p:b.clone(),v:d.clone().multiplyScalar(30).add(P2C.set(-cos(J.lacet)*cos(w)*14*e,sin(w)*12*e+5,sin(J.lacet)*cos(w)*14*e)),t:-q*.012,cib:c?c[1]:-1,g:c?.[2],S,id:a.id,D:S.deg})}this.coup('essaim');G_FX.lumiere(b.x,b.y,b.z,70,.6,.4,1,14,12);J.recul(S.recul)},
  plasma_(a,J){const S=a.s,u=a.u??1,n=S.salve||1;for(let q=0;q<n;q++){const d=J.dirTir.clone(),w=n>1?(q-(n-1)/2)*.07:0,x=d.x,z=d.z;d.x=x*cos(w)-z*sin(w);d.z=x*sin(w)+z*cos(w);d.y+=.03;this.pr2.push({ty:'plasma',p:J.bouche.clone(),v:d.multiplyScalar(S.vit*(.75+.25*u)),t:0,gr:5,S,id:a.id,D:S.deg*(.25+.75*u),R:S.zone*(.55+.45*u),u})}this.coup('plasma',.6+.4*u);J.v.addScaledVector(J.camDir,-3*u);J.recul(S.recul);J.secouer(.25*u)},
  // ---------- Foreur
  pieu_(a,J,o,d){const S=a.s,f=(k=1)=>{const O=P2A.copy(J.p).setY(J.p.y+1.55*J.ech),D=J.camDir.clone(),h=G_ESSAIM.ligne(O.clone(),D,S.port,1.05,S.perce);let tu=0;for(const [t,i] of h){tu+=G_ESSAIM.blesser(i,S.deg*k*G_P.puissance,{genre:'plomb',brise:1.8,dx:D.x,dy:D.y,dz:D.z,pousse:S.pousse,haut:7});this.impact(O.x+D.x*t,O.y+D.y*t,O.z+D.z*t,D,'precision')}a.cul=1;a.pp=0;const b=J.bouche,e=P2B.copy(O).addScaledVector(D,S.port*.85);G_FX.trait(b,e,.22,.10,1.5,1.35,1.1);for(let q=0;q<9;q++)G_FX.p(FUMEE,b.x,b.y,b.z,D.x*hasard(8,22)+autour0(3),D.y*10+autour0(2),D.z*hasard(8,22)+autour0(3),hasard(.25,.6),.12,.9,.60,.56,.50,.35,3);const y=sol(e.x,e.z);if(e.y<y+1.4&&dedans(e.x,e.z)){G_TERRAIN.creuser(e.x,e.z,1.3,.35);G_FX.poussiere(e.x,y,e.z,2.4,7)}this.coup('pieu');if(h.length)G_SON?.j('impact_chair',1);J.recul(S.recul);J.secouer(.34);if(h.length)G_HUD?.touche(tu>0);if(tu>5)G_TEMPS.ralentir(.55,.08)};f();if(S.double)apres(.17,()=>{if(!J.mort)f(.9)})},
  masse_(a,J){const S=a.s,u=a.u??1,x=J.p.x+sin(J.lacet)*S.port*.75,z=J.p.z+cos(J.lacet)*S.port*.75,y=max(sol(x,z),J.p.y-1),R=S.zone*(.6+.4*u);a.cul=1;const k=G_ESSAIM.zone(x,y+.6,z,R,S.deg*u**1.2*G_P.puissance,{pousse:S.pousse,haut:12,brule:false,sonne:1.1,brise:1.6});G_FX.p(ONDE,x,y+.2,z,0,0,0,.40,.6,R*1.5,1.1,.8,.5,1);for(let i=0;i<26;i++){const w=i/26*TAU;G_FX.p(FUMEE,x+cos(w),y+.3,z+sin(w),cos(w)*R*hasard(1.4,2.4),hasard(.5,3),sin(w)*R*hasard(1.4,2.4),hasard(.7,1.5),.4,2.8,.50,.40,.28,.5,2.3,0,0,1)}if(dedans(x,z)&&!LISSE[icm(x,z)])G_TERRAIN.creuser(x,z,R*.45,.7*u);G_CADAVRES.souffler(x,z,R*.8,.8);G_DEBRIS.souffler(x,y,z,R,9);this.coup('masse');J.secouer(.75*u);G_FX.sec=max(G_FX.sec,.7*u);G_HUD?.touche(k>0);if(k>7)G_TEMPS.ralentir(.45,.12);
    if(S.fissure){const dx=sin(J.lacet),dz=cos(J.lacet),id=a.id;for(let t=5;t<S.fissure*u;t+=3.4)apres(t*.020,()=>{const X=x+dx*t+autour0(.8),Z=z+dz*t+autour0(.8);if(!dedans(X,Z))return;const Y=sol(X,Z);this.auteur=id;G_ESSAIM.zone(X,Y+.6,Z,3.6,S.deg*.6,{pousse:20,haut:12,brule:false,sonne:.8});this.auteur=null;G_TERRAIN.creuser(X,Z,1.9,.8);G_FX.poussiere(X,Y,Z,3.4,9,2.4);G_SON?.a('mur_casse',X,Y,Z,.6)})}},
  canon_(a,J){const S=a.s,b=J.bouche.clone(),d=J.dirTir.clone();this.flamme(a,J);this.pr2.push({ty:'obusf',p:b,v:d.multiplyScalar(S.vit),t:0,gr:9,S,id:a.id,D:S.deg,R:S.zone});J.v.addScaledVector(J.camDir,-5.5);J.recul(S.recul);J.secouer(.5);this.bruit('canon',S);this.ejecter(a,J)},
  mortier_(a,J){const S=a.s,b=J.bouche.clone(),q=J.point.clone(),h=hypot(q.x-b.x,q.z-b.z),L=min(h,S.port);if(h>L){q.x=b.x+(q.x-b.x)/h*L;q.z=b.z+(q.z-b.z)/h*L;q.y=sol(q.x,q.z)}for(let k=0;k<S.obus;k++)apres(k*.10,()=>{if(J.mort)return;const e=S.obus>1?2.2+S.obus*.5:0,x=q.x+autour0(e),z=q.z+autour0(e),y=praticable(x,z),T0=max(.9,sqrt(hypot(x-b.x,z-b.z)*2/17)*1.02),B=J.bouche.clone();this.pr2.push({ty:'cloche',p:B,v:new V3((x-B.x)/T0,(y-B.y)/T0+.5*17*T0,(z-B.z)/T0),t:0,gr:17,S,id:a.id,D:S.deg,R:S.zone});this.coup('roquette',.75,.8);G_FX.p(ECLAT,B.x,B.y,B.z,0,0,0,.06,.4,1.1,2.8,1.35,.38,1);for(let i=0;i<6;i++)G_FX.p(FUMEE,B.x,B.y,B.z,autour0(2),hasard(2,6),autour0(2),hasard(.8,1.6),.2,1.4,.5,.47,.42,.45,1.8);J.recul(S.recul*.5);J.secouer(.2)})},
  missiles_(a,J){const S=a.s,C=this.viser_(J,S.verrou,S.port,.6);for(let q=0;q<S.verrou;q++)apres(q*.045,()=>{if(J.mort)return;const c=C.length?C[q%C.length]:null,b=J.bouche;this.pr2.push({ty:'missile2',p:b.clone(),v:P2C.set(J.camDir.x*24+autour0(9),14+autour0(4),J.camDir.z*24+autour0(9)).clone(),t:0,cib:c?c[1]:-1,g:c?.[2],S,id:a.id,D:S.deg,R:S.zone});if(q%3===0)if(!q)this.coup('roquette',.62,1.12);G_SON?.j('robot_missile',.95,1.1);for(let i=0;i<3;i++)G_FX.p(FUMEE,b.x,b.y,b.z,autour0(2),hasard(0,3),autour0(2),.8,.2,1.3,.55,.52,.48,.4,1.8)});J.recul(S.recul)},
  // Leve : il encaisse devant lui. Dans la premiere fraction de seconde, il renvoie
  bouclier(a,tir,dt,J){const S=a.s;if(a.fond>0){a.fond-=dt;a.leve=max(0,(a.leve||0)-dt*7);if(a.fond<=0){a.du=S.dur*.6;G_SON?.j('grenade_prete',.7)}return}a.rp=(a.rp||0)-dt;if(tir){if(!a.on){a.on=1;a.tl=0;G_SON?.j(sonOu('bouclier_leve','armure'),1)}a.tl+=dt;a.leve=min(1,(a.leve||0)+dt*9);J.bouc={a,arc:1.10*(S.arc_||1),miroir:a.tl<(S.miroir||.24),lent:S.lentB||.62,t:.06}}else{a.on=0;a.leve=max(0,(a.leve||0)-dt*7);if(a.rp<0)a.du=min(S.dur,a.du+S.dur*dt/9)}},
  // Un coup recu de face. Renvoie vrai s'il est arrete
  parer(J,d,x,z,genre){const B=J.bouc;if(!B||B.t<=0||B.a.fond>0)return false;const an=abs(angle(atan2(x-J.p.x,z-J.p.z)-J.lacet));if(an>B.arc)return false;const a=B.a,m=J.mains[a.cote??0];a.rp=1.3;this.blocs++;this.usage[a.id]=(this.usage[a.id]||0)+1;const b=P2A.copy(J.p).setY(J.p.y+1.5).add(P2B.set(sin(J.lacet),0,cos(J.lacet)));if(B.miroir){G_SON?.j(sonOu('bouclier_renvoi','rail'),.9,SONS.bouclier_renvoi?1:1.6);G_FX.p(ONDE,b.x,b.y,b.z,0,0,0,.25,.5,3.4,.9,1.5,2.4,1);const l=hypot(x-J.p.x,z-J.p.z)||1,R=genre==='acide'||genre==='souffle'?6:4;this.auteur=a.id;G_ESSAIM.zone(J.p.x+(x-J.p.x)/l*4,J.p.y+1,J.p.z+(z-J.p.z)/l*4,R,220*(G_ESSAIM.force||1)*G_P.puissance,{pousse:30,haut:10,brule:false,sonne:1.2});this.auteur=null;J.secouer(.3);return true}
    a.du-=d*(genre==='souffle'?1.3:1);J.secouer(.2+d/120);J.v.x-=sin(J.lacet)*min(4,d*.05);J.v.z-=cos(J.lacet)*min(4,d*.05);for(let i=0;i<7;i++)G_FX.p(ETINCELLE,b.x,b.y+autour0(.5),b.z,autour0(7),hasard(0,6),autour0(7),.4,.05,.01,3,2,.8,1,1,14,.03);G_SON?.j(sonOu('bouclier_bloc','impact_metal'),.9,hasard(.85,1.1));if(a.du<=0){a.du=0;a.fond=S_(a).rech;a.on=0;G_SON?.j('segment_perdu',1);G_HUD?.dire('Bouclier en surchauffe',1.6)}return true},
  // ---------- Convoyeur : coller, puis faire sauter
  ventouse_(a,J){const S=a.s;while(this.vents.length>=S.charg){const v=this.vents.shift();this.sauter_(v)}const v={ty:'ventouse',p:J.bouche.clone(),v:J.dirTir.clone().multiplyScalar(S.vit).add(P2C.set(0,2.5,0)),t:0,gr:15,S,id:a.id,D:S.deg,R:S.zone};this.pr2.push(v);this.vents.push(v);G_SON?.j(sonOu('ventouse','grenade_lance'),1);J.recul(S.recul);const b=J.bouche;for(let i=0;i<4;i++)G_FX.p(FUMEE,b.x,b.y,b.z,J.camDir.x*8+autour0(2),autour0(1.5),J.camDir.z*8+autour0(2),.35,.06,.5,.7,.68,.62,.35,3)},
  detoner(){if(!this.vents.length){G_SON?.j('vide',.7);return}G_SON?.j(sonOu('declencheur','culasse'),1);const L=this.vents.splice(0);L.forEach((v,i)=>apres(i*.035+.10,()=>this.sauter_(v)))},
  sauter_(v){if(v.mort)return;v.mort=1;this.auteur=v.id;this.explosion(v.p.x,v.p.y+.1,v.p.z,v.R,v.D,{brise:v.S.brise,fort:.12});this.auteur=null},
  // ---------- Projectiles des trois classes
  projectiles2(dt,J){
    for(let k=this.pr2.length-1;k>=0;k--){const o=this.pr2[k];if(o.mort){this.pr2.splice(k,1);continue}o.t+=dt;if(o.t<0)continue;const p=o.p,S=o.S;
      if(o.colle){ // Collee : elle suit la bete, ou reste ou elle est
        const c=o.colle;if(c.i>=0){if(fGen[c.i]===c.g&&(fEt[c.i]===1||fEt[c.i]===2))G_ESSAIM.centre(c.i,p).add(c.d);else{o.colle={i:-99};o.v.set(0,-1,0);o.tombe=1}}else if(c.i<=-10&&c.i>-90){const g=GEANTS[-10-c.i];if(g?.vif)g.centre(p).add(c.d);else{o.colle={i:-99};o.tombe=1}}if(o.tombe){const y=praticable(p.x,p.z)+.08;o.v.y-=18*dt;p.y=max(y,p.y+o.v.y*dt);if(p.y<=y)o.tombe=0}if((U.temps.value*3+o.p.x|0)%2)G_FX.p(HALO,p.x,p.y+.1,p.z,0,0,0,.05,.30,.25,2.0,.35,.08,1);continue}
      const av=P2A.copy(p).clone();if(o.gr)o.v.y-=o.gr*dt;
      if(o.ty==='trait'||o.ty==='missile2'){ // Ils se tournent vers leur cible, et en changent si elle meurt
        let c=null;if(o.cib!==-1&&G_ESSAIM.vivante(o.cib,o.g))c=G_ESSAIM.centre(o.cib,P2B);else{const i=G_ESSAIM.plusProche(p.x+o.v.x*.3,p.y,p.z+o.v.z*.3,26);if(i>=0){o.cib=i;o.g=fGen[i];c=G_ESSAIM.centre(i,P2B)}else o.cib=-1}const vm=o.ty==='trait'?62:74,w=min(1,o.t*3);if(c){const e=P2C.copy(c).sub(p).normalize().multiplyScalar(vm);o.v.lerp(e,vers(3+9*w,dt))}else if(o.ty==='missile2')o.v.y-=6*dt;const l=o.v.length()||1;o.v.multiplyScalar(mix(l,vm,vers(3,dt))/l)}
      p.addScaledVector(o.v,dt);const d=PRO_D.copy(p).sub(av).clone(),L=d.length()||1e-6;d.divideScalar(L);let fin=o.t>(o.ty==='trait'?3.2:o.ty==='missile2'?6:9),t=1e9,bete=-1;const h=G_ESSAIM.ligne(av,d,L,o.ty==='plasma'?.7*(o.u||1):.3,1);if(h.length){t=h[0][0];bete=h[0][1]}const td=min(G_FORT.rayon(av,d,L+.05),rayonSol(av,d,L+.05));if(td<t){t=td;bete=-1}if(max(abs(p.x),abs(p.z))>G_MAREE.bord&&G_MAREE.viv&&bete===-1&&t>L&&G_MAREE.proche(p.x,p.y,p.z,2.2))fin=true;
      // Trainees
      if(o.ty==='trait'){G_FX.trait(av,p,.05,.22,...VIOLET);G_FX.p(HALO,p.x,p.y,p.z,0,0,0,.05,.5,.4,...VIOLET,1)}else if(o.ty==='plasma'){const u=o.u||1;for(let q=0;q<2;q++)G_FX.p(HALO,p.x,p.y,p.z,o.v.x,o.v.y,o.v.z,.05,.9+1.4*u,.7+u,1.1,.5,2.7,1);G_FX.p(ETINCELLE,p.x+autour0(.6*u),p.y+autour0(.6*u),p.z+autour0(.6*u),-o.v.x*.1,0,-o.v.z*.1,.4,.05,.01,1.6,.8,3,1,1,0,.04);if(random()<dt*20)G_FX.lumiere(p.x,p.y,p.z,80,.6,.35,1,16,10)}
      else if(o.ty==='missile2'){for(let q=0;q<2;q++){const u=random()*L;G_FX.p(FUMEE,p.x-d.x*u,p.y-d.y*u,p.z-d.z*u,autour0(.5),autour0(.5),autour0(.5),hasard(.6,1.2),.10,.75,.52,.50,.47,.42,1)}G_FX.p(HALO,p.x,p.y,p.z,0,0,0,.05,.7,.6,2.0,.9,.25,1)}
      else if(o.ty==='obusf'||o.ty==='cloche'){if(random()<dt*70)G_FX.p(FUMEE,p.x,p.y,p.z,0,0,0,.8,.12,.7,.45,.44,.42,.4,1);G_FX.p(HALO,p.x,p.y,p.z,0,0,0,.05,.7,.6,2.4,1.0,.25,1)}
      else if(o.ty==='fumi'){G_FX.p(FUMEE,p.x,p.y,p.z,0,.6,0,1.2,.1,.9,.75,.22,.12,.5,1)}
      if(t<=L){p.copy(av).addScaledVector(d,max(0,t-.02));if(o.ty==='ventouse'){o.v.set(0,0,0);o.colle=bete!==-1?{i:bete,g:bete>=0?fGen[bete]:0,d:p.clone().sub(G_ESSAIM.centre(bete,P2B))}:{i:-99};if(bete!==-1)o.colle.d.clampLength(0,bete<0?14:1.3);G_SON?.a('grenade_rebond',p.x,p.y,p.z,.6,1.4);continue}fin=true}
      if(!fin)continue;this.pr2.splice(k,1);if(o.ty==='ventouse'){const i=this.vents.indexOf(o);if(i>=0)this.vents.splice(i,1);continue}if(o.ty==='fumi'){o.fait?.(p.x,p.z);continue}this.auteur=o.id;
      if(o.ty==='trait'&&!S.zone){let m=0;if(bete!==-1){m=G_ESSAIM.blesser(bete,o.D*G_P.puissance,{genre:'balle',dx:d.x,dy:d.y,dz:d.z,pousse:7});G_HUD?.touche(m>0)}for(let q=0;q<5;q++)G_FX.p(ETINCELLE,p.x,p.y,p.z,autour0(7),hasard(0,7),autour0(7),.35,.04,.01,1.7,.9,3.2,1,1,14,.03);G_FX.p(ECLAT,p.x,p.y,p.z,0,0,0,.06,.3,.8,1.4,.7,3,.9);if(random()<.4)G_SON?.a('impact_chitine',p.x,p.y,p.z,.6,1.2)}
      else this.explosion(p.x,p.y+.1,p.z,o.R||S.zone||4,o.D,{ty:o.ty==='plasma'||o.ty==='trait'?'plasma':'feu',brise:S.brise,fort:.10});this.auteur=null}
  },
  // ---------- Appeler
  appeler(a,tir,dt,J){
    const S=a.s,f=a.f;if(S.tps&&a.m<=0){a.ct-=dt;if(a.ct<=0)this.pret(a)}const nv=tir&&!a.app;a.app=tir;if(f!=='bombardier'&&f!=='guide'&&!nv)return;
    if(a.m<=0&&(nv||!a.deb&&!a.ap)){if(nv){G_SON?.j('ui_refus',.7);G_HUD?.dire(S.tps?'Prêt dans '+ceil(a.ct)+' s':'Encore '+nb(S.cr-a.cr)+' prises',1.2)}if(!a.lance_)return}
    const q=J.point,loin=hypot(q.x-J.p.x,q.z-J.p.z);
    if(f==='bombardier'){if(tir&&a.m>0){a.deb??=q.clone();const D=a.deb,dx=q.x-D.x,dz=q.z-D.z,l=hypot(dx,dz);a.an=l>3?atan2(dx,dz):J.lacet;this.tracer(D.x,D.z,a.an,S.obus*9,(S.avions||1)*7)}else if(a.deb){this.frappes.push({ty:'bombes',x:a.deb.x,z:a.deb.z,an:a.an,t:-S.delai,k:0,S,id:a.id});a.deb=null;this.consommer(a);this.demander(S)}return}
    if(f==='guide'){if(tir&&(a.m>0||a.lance_)){G_FX.trait(J.bouche,q,.02,.05,2.6,.25,.12);G_FX.p(HALO,q.x,q.y+.2,q.z,0,0,0,.05,1.2,1,2.6,.3,.1,1);this.laser=q.clone();if(!a.lance_){a.ap=(a.ap||0)+dt;if(a.ap>=S.charge){a.ap=0;a.lance_=S.obus;a.lt=0;this.consommer(a);this.demander(S)}}}else if(!a.lance_)a.ap=0;return}
    if(f==='appui'){this.frappes.push({ty:'appui',x:q.x,z:q.z,y:q.y,an:J.lacet+PI/2+autour0(.5),t:-S.delai,k:0,S,id:a.id});G_FX.trait(J.bouche,q,.03,.25,2.4,.5,.15);this.consommer(a);this.demander(S)}
    else if(f==='fumigene'){const [p,v]=this.depart(J);v.multiplyScalar(1.15);this.pr2.push({ty:'fumi',p,v,t:0,gr:21,S,id:a.id,fait:(x,z)=>{this.frappes.push({ty:'artillerie',x,z,t:-S.delai,k:0,S,id:a.id});this.demander(S)}});G_SON?.j('grenade_lance',.9);J.gren=1;this.consommer(a)}
    else if(f==='satellite'){if(this.foudre)return;this.foudre={t:-1.7,p:q.clone(),e:0,c:0,k:0,n:S.rayons||1,D:S.deg*(S.rayons?1.5:1),R:S.rayons?14:8.8,id:a.id};G_SON?.j('foudre_appel',1.1);this.consommer(a);this.demander(S)}
    else if(f==='poste'){const n=S.obus,L=J.lacet;let k=0;for(let i=0;i<n;i++){const w=L+(n>1?(i-(n-1)/2)*.7:0),x=J.p.x+sin(w)*3,z=J.p.z+cos(w)*3,t=G_TOURS.poser(S.flamme?'flammes':'mitrailleuse',{x,z,y:praticable(x,z)},w,null);if(t){t.tmp=S.vieS;t.mul=S.deg/7;t.ech=.72;t.id=a.id;k++}}if(k){this.consommer(a);G_SON?.j('ui_pose'in SONS?'ui_pose':'tour_pose',.9)}}
    else if(f==='soin'){if(this.soignes.length>=S.obus)this.soignes.shift();const x=J.p.x+sin(J.lacet)*2.4,z=J.p.z+cos(J.lacet)*2.4;this.soignes.push({id:a.id,x,z,y:praticable(x,z),t:S.vieS,R:S.ray,cap:J.lacet+PI});this.consommer(a);G_SON?.j(sonOu('ui_pose','tour_pose'),.9)}
    else if(f==='marcheur'){const x=lim(q.x,J.p.x-S.port,J.p.x+S.port),z=lim(q.z,J.p.z-S.port,J.p.z+S.port);if(loin>S.port||normaleDe(HS,x,z,T1,2).y<.85||abs(x)<8&&abs(z)<8){G_SON?.j('ui_refus');G_HUD?.dire('Pas ici',1);return}const r=G_ROBOTS.poster('robot',x,z,J.lacet,1);if(r){r.a_=a.id;r.mul=S.deg;r.pv*=S.vie;r.pvM=r.pv;r.sien=1;this.consommer(a);G_SON?.j(sonOu('appel','cor'),.6);G_HUD?.dire('Marcheur en approche',1.8)}}
  },
  demander(S){G_SON?.j(sonOu('appel','radio_ouvre'),.8);G_HUD?.dire(S.nom+' : en route',1.6)},
  // La ligne des bombardiers, dessinee au sol pendant qu'on la regle
  tracer(x,z,an,L,w){const s=sin(an),c=cos(an);for(let i=0;i<14;i++){const t=random()*L,u=(random()<.5?-1:1)*w*.5,X=x+s*t+c*u,Z=z+c*t-s*u,y=sol(X,Z)+.4;G_FX.p(HALO,X,y,Z,0,0,0,.10,.7,.5,2.3,.55,.12,.9)}for(const u of [-1,1])for(let k=0;k<6;k++){const t=k/5*L,X=x+s*t+c*u*w*.5,Z=z+c*t-s*u*w*.5;G_FX.p(HALO,X,sol(X,Z)+.4,Z,0,0,0,.05,1.1,1,2.3,.55,.12,.8)}},
  // ---------- Ce qui tombe du ciel
  majFrappes(dt,J){
    for(let k=this.frappes.length-1;k>=0;k--){const F=this.frappes[k],S=F.S;F.t+=dt;let fin=false;this.auteur=F.id;
      if(F.ty==='missile'){const c=this.laser&&F.t<2.4?F.c.lerp(this.laser,vers(5,dt)):F.c,e=P2B.copy(c).sub(F.p);const l=e.length();F.v.lerp(e.multiplyScalar(95/l),vers(2.4,dt));const av=F.p.clone();F.p.addScaledVector(F.v,dt);for(let q=0;q<3;q++){const u=random();G_FX.p(FUMEE,mix(av.x,F.p.x,u),mix(av.y,F.p.y,u),mix(av.z,F.p.z,u),autour0(.8),autour0(.8),autour0(.8),hasard(1,2),.25,1.5,.55,.53,.5,.45,.8)}G_FX.p(HALO,F.p.x,F.p.y,F.p.z,0,0,0,.05,1.6,1.3,2.4,1.1,.3,1);if(F.p.y<=praticable(F.p.x,F.p.z)+.4||l<2.5){this.explosion(F.p.x,max(F.p.y,sol(F.p.x,F.p.z)+.2),F.p.z,S.zone,S.deg,{fort:.05});fin=true}if(F.t>9)fin=true}
      else if(F.ty==='artillerie'){const y=sol(F.x,F.z);if(random()<dt*30)G_FX.p(FUMEE,F.x+autour0(.3),y+.2,F.z+autour0(.3),autour0(.6)+U.vent.value.x,hasard(3,6),autour0(.6)+U.vent.value.y,hasard(2,4),.4,2.8,.72,.20,.11,.55,.5,-.2);{const n=S.obus,T0=4.2*max(1,n/14);F.im??=[];while(F.im.length<n&&F.t>F.im.length/n*T0-.92){const a=random()*TAU,r=sqrt(random())*S.ray,x=F.x+cos(a)*r,z=F.z+sin(a)*r;F.im.push([x,z]);G_SON?.a(sonOu('siffle','roquette'),x,sol(x,z)+20,z,.7)}while(F.k<n&&F.t>F.k/n*T0){const [x,z]=F.im[F.k++],Y=sol(x,z);G_FX.trait(P2A.set(x+autour0(14),Y+90,z+autour0(14)),P2B.set(x,Y,z),.09,.10,2.4,1.2,.4);this.explosion(x,Y+.2,z,S.zone,S.deg,{fort:.08})}if(F.k>=n)fin=true}}
      else if(F.ty==='appui'){const n=S.obus,T0=1.5,np=S.passes||1,L=n/np*1.75;if(F.t>-.9&&!F.s){F.s=1;G_SON?.a(sonOu('avion','decollage'),mix(F.x,J.p.x,.5),J.p.y+50,mix(F.z,J.p.z,.5),1.2,1.5,3)}while(F.t>0&&F.k<n&&F.t>(F.k%(n/np|0))/(n/np)*T0+(F.k/(n/np)|0)*.9){const j=F.k%(n/np|0),q=F.k/(n/np)|0,a=F.an+q*PI*.5,t=(j/(n/np)-.5)*L,x=F.x+sin(a)*t+autour0(1),z=F.z+cos(a)*t+autour0(1),Y=praticable(x,z);F.k++;G_FX.trait(P2A.set(x-sin(a)*42,Y+48,z-cos(a)*42),P2B.set(x,Y,z),.06,.10,2.8,1.5,.4);G_ESSAIM.zone(x,Y+.5,z,S.zone,S.deg*G_P.puissance,{pousse:14,haut:7,brule:false});G_MAREE.zone(x,Y+.5,z,S.zone,S.deg);G_FX.poussiere(x,Y,z,2.4,6,2);G_FX.p(ECLAT,x,Y+.4,z,0,0,0,.06,.5,1.6,2.8,1.4,.5,.9);if(dedans(x,z)&&random()<.6)G_TERRAIN.creuser(x,z,1.1,.3);G_SON?.a('tour_tir',x,Y,z,1.3,.7)}if(F.k>=n)fin=true;F.av=[[F.an,F.t]]}
      else if(F.ty==='bombes'){const na=S.avions||1,L=S.obus*9,vit=62,dep=70;if(F.t>-1.4&&!F.s){F.s=1;G_SON?.a(sonOu('avion','decollage'),mix(F.x,J.p.x,.55),J.p.y+50,mix(F.z,J.p.z,.55),1.8,1,4)}const s=sin(F.an),c=cos(F.an);F.pos=[];for(let q=0;q<na;q++){const col=q%3-(min(na,3)-1)/2,rg=q/3|0,t=(F.t)*vit-dep*.0-rg*34,u=col*13;F.pos.push([F.x+s*t+c*u,Y0+44+rg*4+abs(col)*2,F.z+c*t-s*u,F.an])}
        if(F.t>0){const n=S.obus*na;while(F.k<n){const q=F.k%na,j=F.k/na|0,rg=q/3|0,tt=(j*9+rg*34)/vit+.5;if(F.t<tt)break;F.k++;const col=q%3-(min(na,3)-1)/2,x=F.x+s*j*9+c*col*13+autour0(2),z=F.z+c*j*9-s*col*13+autour0(2),Y=sol(x,z);this.explosion(x,Y+.2,z,S.zone,S.deg,{fort:.05});if(S.nap&&dedans(x,z))for(let w=0;w<2;w++)this.enflammer(x+autour0(5),z+autour0(5),3,14,S.rel)}if(F.t>L/vit+(na>3?3.4:2.6))fin=true}}
      if(fin)this.frappes.splice(k,1)}this.auteur=null;
    // Postes de soin : l'armure, les Baudets, puis la tole
    for(let k=this.soignes.length-1;k>=0;k--){const q=this.soignes[k];q.t-=dt;if(q.t<=0){this.soignes.splice(k,1);continue}if(hypot(J.p.x-q.x,J.p.z-q.z)<q.R&&!J.mort&&J.vie<J.vieM){J.vie=min(J.vieM,J.vie+dt*.42);this.soins+=dt;this.usage[q.id]=(this.usage[q.id]||0)+dt}for(const b of G_BAUDETS.L)if(b.a&&hypot(b.p.x-q.x,b.p.z-q.z)<q.R){if(b.pv<=0){b.t+=dt*4}else b.pv=min(170,b.pv+dt*22)}for(const r of G_ROBOTS.L)if(r.a&&r.pv>0&&hypot(r.p.x-q.x,r.p.z-q.z)<q.R)r.pv=min(r.pvM||r.S.pv,r.pv+dt*60);q.e=(q.e||0)-dt;if(q.e<0){q.e=.55;for(const e of G_FORT.E)if(e.vif&&e.vif<e.n&&hypot(e.x-q.x,e.z-q.z)<q.R+2){if(G_FORT.reparer(e))break}}if(random()<dt*16){const a=random()*TAU,r=sqrt(random())*q.R;G_FX.p(HALO,q.x+cos(a)*r,sol(q.x+cos(a)*r,q.z+sin(a)*r)+.2,q.z+sin(a)*r,0,1.4,0,1.2,.22,.1,.35,1.5,.9,.8)}G_FX.p(ONDE,q.x,q.y+.1,q.z,0,0,0,.05,q.R*2.04,q.R*2.04,.10,.5,.32,.35)}
  },
  // ---------- Monter dans le marcheur, et en descendre
  monter(J){if(J.pilote){J.descendre();return}let m=null,b=7;for(const r of G_ROBOTS.L)if(r.a&&r.sien&&r.pv>0&&!(r.ciel>0)){const d=hypot(r.p.x-J.p.x,r.p.z-J.p.z);if(d<b){b=d;m=r}}if(m)J.embarquer(m)},
  // ---------- Dessin
  dessinerArme(a,p,q,k,J){
    const n=modA(a.f),L=this.lots[n],P=this.poses[n]?.[k]?.repos();if(!L||!P)return;const o=P.o.i,S=a.s,f=a.f,ra=a.r>0?1-a.r/a.rT:0,u=a.ap>0?min(1,a.ap/(S.charge||1)):0,e=J.ech;
    if(f==='pieu'&&o.culasse!==undefined){a.pp=(a.pp??1)+dtG*5.5;const w=a.pp<.16?a.pp/.16:a.pp<1?1-doux((a.pp-.16)/.84):0;P.d[o.culasse].set(0,0,1.05*w)}
    else if(f==='masse'&&o.culasse!==undefined)P.d[o.culasse].set(0,0,-.16*u+.10*a.cul);
    else if(o.culasse!==undefined)P.d[o.culasse].set(0,0,-.07*a.cul);
    if(f==='rotatif'&&o.canons!==undefined)P.tourne('canons',0,0,a.ang);else if(f==='plasma'&&o.canons!==undefined){a.ang=(a.ang||0)+dtG*(1.2+9*u);P.tourne('canons',0,0,a.ang)}else if(f==='lance'&&o.levier!==undefined){a.ang=(a.ang||0)+dtG*(1+14*u);P.tourne('levier',0,0,a.ang)}else if(f==='essaim'&&o.levier!==undefined){const w=max(0,min(1,a.c*S.cad))**.5;P.tourne('levier',-.7*w);if(o.culasse!==undefined){P.d[o.culasse].set(0,0,0);P.tourne('culasse',.7*w)}}
    if(o.chargeur!==undefined){if(['mortier','ventouse','rayon'].includes(f)){a.tb=(a.tb||0)+((a.nt||0)*TAU/(f==='mortier'?3:10)-(a.tb||0))*.3;P.tourne('chargeur',0,0,a.tb+(f==='rayon'?U.temps.value*(a.tirait?9:1):0))}if(ra>0&&f!=='rayon'){const w=ra<.5?doux((ra-.12)/.16):1-doux((ra-.46)/.10);P.d[o.chargeur].y-=.5*w;P.e[o.chargeur]=w>.98?0:1}else P.e[o.chargeur]=1}
    if(n==='arme_balise'&&o.levier!==undefined)P.tourne('levier',a.m>0||a.lance_?-1.1:0);
    P.calcul().ecrire();const mu=S.appel?(a.m>0?1:S.cr?a.cr/S.cr:1-a.ct/(S.tps||1)):a.r>0?0:a.m/S.charg,lu=f==='bouclier'?.2:J.cl==='v'?(J.panne?.08:.35+.65*max(u,a.tirait?1:0)):.6,ch=f==='bouclier'?1-a.du/S.dur:a.chaud**1.4,c=J.cl==='v'?f==='rayon'||f==='arc'?[.5,1.3,2.7]:[1.3,.6,2.8]:[2.2,1.0,.3];L.ajoute(p.x,p.y,p.z,e,q,P.ligne,mu,ch,lu,...c,0)},
  dessinerClasse(){
    const J=G_J,c=G_R.cam.position;if(this.lv){for(const l of this.lv)l.debut();for(const v of this.vents)if(!v.mort){const d=v.p.distanceTo(c);this.lv[d<20?0:1].ajoute(v.p.x,v.p.y,v.p.z,1.5,0,0,0,1,16777215,0,.5,-1,0,0,0,2)}for(const l of this.lv)l.fin()}
    if(this.la){for(const l of this.la)l.debut();for(const F of this.frappes)for(const [x,y,z,an] of F.pos||[]){QA.setFromAxisAngle(HAUT,an);this.la[hypot(x-c.x,y-c.y,z-c.z)<120?0:1].ajoute(x,y,z,this.eA,QA.x,QA.y,QA.z,QA.w,16777215,0,.3)}for(const F of this.frappes)if(F.ty==='appui'&&F.t>-1){const t=F.t*70-40,x=F.x+sin(F.an)*t,z=F.z+cos(F.an)*t;QA.setFromAxisAngle(HAUT,F.an);this.la[0].ajoute(x,Y0+58,z,this.eA*.8,QA.x,QA.y,QA.z,QA.w)}for(const l of this.la)l.fin()}
    if(this.ls){this.ls.debut();for(const q of this.soignes){QA.setFromAxisAngle(HAUT,q.cap);this.ls.ajoute(q.x,q.y-.05,q.z,.72,QA.x,QA.y,QA.z,QA.w,16777215,0,.5,-1,0,0,0,2)}this.ls.fin()}
  },
});
const S_=a=>a.s;

// ===== 90-partie.js
// La partie : une mission choisie, trois armes au plus, une caravane a garder. Tuer debloque les armes ; proteger le forage paie la base.
const REG0={sens:1,inv:false,secousse:1,vol:.85,mus:.7,ech:1},lire=(k,d)=>{try{return JSON.parse(localStorage.getItem(k))??d}catch{return d}},garder=(k,v)=>{try{localStorage.setItem(k,JSON.stringify(v));return true}catch{return false}};
// m : effectif. d : morsures. v : armure rendue par mort. k : resistance de l'Essaim, de la premiere a la derniere mission, face a une arme sans etoile au plafond. mat : materiaux livres
const DIF=[
  {n:'Contrat simple',c:'Simple',t:'Réglé pour des armes de niveau 1 à 20.',m:1,d:.55,v:1/35,k:[1,.26],mat:1},
  {n:'Contrat lourd',c:'Lourd',t:'Réglé pour des armes de niveau 22 à 40.',m:1.05,d:.70,v:1/48,k:[1.10,.64],mat:1.15},
  {n:'Sans retour',c:'Sans retour',t:'Réglé pour des armes de niveau 41 à 50, bien révisées.',m:1.12,d:.76,v:1/52,k:[1.26,.62],mat:1.3},
];
// Au titre et dans les menus, le desert vit, mais personne ne tire de projectile que nul ne suivrait
const enBataille=()=>G_P?.etat==='jeu'&&G_P.phase!=='camp'||G_P?.etat==='mort';
// MAT : materiaux d'une mission gagnee pour la premiere fois. Six dixiemes livres par les Baudets pendant le combat, le reste au ravitaillement. La rejouer en rapporte un tiers
const MAT=[52,70,120,96,124,220,170,210,380,280,340,620,440,560,900],REJOUE=.34,POIDS=[1,6,3],P_COLOSSE=30,P_REINE=600,ENCORE_MAX=3,TOMBE=.5,PARTAGE=.4;
// Un profil lu ou colle est entierement verifie avant d'etre accepte : armes connues, etoiles entre 0 et 5, trois armes au plus
function nettoyerProfil(p){
  const ob=x=>x&&typeof x==='object'&&!Array.isArray(x),en=(v,a,b)=>Number.isFinite(+v)?lim(floor(+v),a,b):a;if(!ob(p)||p.v!==4||!ob(p.armes))return null;const q=PROFIL0();
  for(const id of Object.keys(p.armes)){const a=Object.hasOwn(PAR_ID,id)?PAR_ID[id]:null,o=p.armes[id];if(!a||!ob(o))continue;const e={};for(const k of a.car)e[k]=en(ob(o.e)?o.e[k]:0,0,EMAX);q.armes[id]={e,n:en(o.n,1,1e6),s:en(o.s,0,SECOURS-1),u:en(o.u,0,1e9)}}
  if(ob(p.fait))for(let d=0;d<3;d++)for(let g=0;g<NG;g++){const n=en(p.fait[d+'-'+g],0,1e6);if(n)q.fait[d+'-'+g]=n}
  if(Array.isArray(p.camp))for(let d=0;d<3;d++){const c=p.camp[d];if(!ob(c))continue;q.camp[d]={mat:en(c.mat,0,1e6),soute:en(c.soute,0,1e6),etat:en(c.etat,0,4),base:nettoyerBase(c.base),sol:nettoyerSol(c.sol),acquis:{},fouille:ob(c.fouille)?{c:en(c.fouille.c,0,4),m:en(c.fouille.m,0,2**30)}:{c:0,m:0},lus:en(c.lus,0,1e6)};if(ob(c.acquis))for(let g=0;g<NG;g++){const v=en(c.acquis[g],0,1e5);if(v)q.camp[d].acquis[g]=v}}
  if(ob(p.atelier)){const a=p.atelier,d=ob(a.defi)?a.defi:{};q.atelier.base=nettoyerBase(a.base).map(({m,...o})=>o);q.atelier.sol=nettoyerSol(a.sol);q.atelier.etat=en(a.etat??4,0,4);const V=Array.isArray(d.V)?NV.filter(v=>d.V.includes(v)):[];q.atelier.defi={n:en(d.n??1500,50,6000),V:V.length?V:['S'],s:en(d.s,0,40),a:en(d.a,0,20),col:en(d.col,0,8),h:Number.isFinite(d.h)?lim(d.h,.4,15):1.2,sous:d.sous?1:0,reine:d.reine?1:0}}
  if(ob(p.soldat))q.soldat={nom:typeof p.soldat.nom==='string'?p.soldat.nom.replace(/[^\p{L}\p{N} .'’-]/gu,'').slice(0,14):'',coul:en(p.soldat.coul,0,7),emb:en(p.soldat.emb,0,7)};if(Array.isArray(p.plans))q.plans=[0,1,2].map(i=>ob(p.plans[i])?{nom:String(p.plans[i].nom||'').slice(0,24),base:nettoyerBase(p.plans[i].base),sol:nettoyerSol(p.plans[i].sol),etat:en(p.plans[i].etat??4,0,4)}:null);
  if(CLE.includes(p.cl))q.cl=p.cl;{/* Un profil d'avant les armures recoit celles que sa campagne lui aurait values */let n=0;for(const k of Object.keys(q.fait)){const [d,g]=k.split('-').map(Number);n=max(n,g+1+d*NG)}q.arm={};for(const k of CLE)q.arm[k]=ob(p.arm)?en(p.arm[k],0,3):ARMURES[k].r.filter((r,i)=>i&&r.des<=n).length;if(ARMURES[q.cl].des>n)q.cl='c'}if(ob(p.prises))for(const k of CLE)q.prises[k]=en(p.prises[k],0,1e12);if(ob(p.eq))for(const k of CLE)if(Array.isArray(p.eq[k]))q.eq[k]=Array.from({length:CLASSES[k].emp},(_,i)=>{const id=p.eq[k][i];return typeof id==='string'&&Object.hasOwn(PAR_ID,id)&&vaDans(id,k,i)?id:null});if(Array.isArray(p.der))q.der=[en(p.der[0],0,2),en(p.der[1],0,NG-1)];for(const k of ['tues','colosses','parties','temps'])q[k]=en(p[k],0,1e12);
  // Toute arme dont le nombre de prises est atteint est la, l'equipement de depart compris
  for(const a of ARMES)if(a.pr<=q.prises[a.cl])q.armes[a.id]??={e:{},n:1};for(const k of CLE)q.eq[k]=q.eq[k].map(id=>id&&q.armes[id]?id:null);return q}
// Quelle arme va dans quel emplacement : le reacteur et le vehicule ont le leur
function vaDans(id,cl,i){const a=PAR_ID[id];if(!a||a.cl!==cl)return false;const F=FAM[a.f];return cl==='v'?(i===2)===!!F.passif:cl==='a'?(i===3)===!!F.vehicule:true}
// Une arme qui se suffit : elle blesse, et n'attend pas des morts pour etre prete. Sans elle, un Convoyeur pourrait partir les mains vides
const offensive=id=>{if(!id)return false;const f=PAR_ID[id].f,F=FAM[f];return !F.passif&&!F.vehicule&&f!=='bouclier'&&f!=='soin'&&!(F.cr&&!F.tps)};
// Un plan de base : pieces connues, positions finies, deux cent vingt ouvrages au plus
const OUV_MAX=220;
function nettoyerBase(L){if(!Array.isArray(L))return [];const R=[];for(const o of L){if(R.length>=OUV_MAX)break;if(!o||typeof o!=='object'||typeof o.k!=='string'||!Object.hasOwn(DEFENSES,o.k)||![o.x,o.s,o.a].every(Number.isFinite)||abs(o.x)>130||abs(o.s)>130)continue;const q={k:o.k,x:o.x,s:o.s,a:angle(o.a)};if(Number.isFinite(o.h)&&o.h>.3&&o.h<20)q.h=o.h;if(o.m)q.m=1;if(o.g)q.g=o.m?1:2;R.push(q)}return R}
const nettoyerSol=L=>Array.isArray(L)?L.filter(o=>o&&Object.hasOwn(TERRE,o.t)&&[o.x,o.s].every(Number.isFinite)&&abs(o.x)<140&&abs(o.s)<140).slice(0,240).map(o=>({t:o.t,x:o.x,s:o.s,R:4.5})):[];
// Au demarrage : un profil illisible ou incomplet est mis de cote, jamais efface
const lireProfil=()=>{let t=null,o=null,p=null;try{t=localStorage.getItem('tlc8-profil')}catch{}if(!t)return null;try{o=JSON.parse(t);p=nettoyerProfil(o)}catch{}if(!p||!profilEntier(o))try{localStorage.setItem('tlc8-profil-abime',t)}catch{}return p};
// Un texte colle doit etre un profil entier : a moitie vide, il effacerait des heures de jeu
const profilEntier=p=>{const ob=x=>!!x&&typeof x==='object'&&!Array.isArray(x),su=id=>typeof id==='string'&&Object.hasOwn(PAR_ID,id);if(!ob(p)||p.v!==4||!ob(p.armes)||!ob(p.fait)||!ob(p.eq)||!CLE.every(k=>Array.isArray(p.eq[k]))||!ob(p.prises)||!CLE.every(k=>Number.isFinite(p.prises[k]))||!Array.isArray(p.der)||p.der.length!==2||!p.der.every(Number.isFinite)||!Number.isFinite(p.parties)||!Number.isFinite(p.tues)||!Array.isArray(p.camp)||p.camp.length!==3||!p.camp.every(c=>ob(c)&&Array.isArray(c.base)&&Number.isFinite(c.mat)&&Number.isFinite(c.etat)&&ob(c.acquis))||!ob(p.atelier)||!ob(p.atelier.defi)||!Array.isArray(p.atelier.base)||!Array.isArray(p.atelier.sol)||!Array.isArray(p.plans)||!ob(p.soldat))return false;const L=Object.keys(p.armes).filter(su);return L.length>0&&L.every(id=>ob(p.armes[id])&&ob(p.armes[id].e))&&CLE.some(k=>p.eq[k].some(id=>su(id)&&L.includes(id)))};
// Trois assauts tires des reglages du defi
function defiB(o){const V=o.V.length?o.V:['S'],x=[lim(1-(o.s+o.a)/100,.4,1),o.s/100,o.a/100],sc=[[0,'cor']],T=[0,72,146],P=[.32,.30,.38];let cu=0,pr=0;T.forEach((t,k)=>{if(k)sc.push([t-2,'assaut',k+1],[t,'cor']);V.forEach((v,i)=>{cu+=P[k]/V.length;const q=round(o.n*cu)-pr;pr+=q;if(q>0)sc.push([t+i*5,'maree',v,q,18,x,{avance:.6}])})});for(let i=0;i<o.col;i++)sc.push([(i%3)*70+8,'colosses',V[i%V.length],1,.5]);if(o.sous)for(const t of [30,60,105,160])sc.push([t,'sape','joueur',0,24,4]);if(o.reine)sc.push([150,'reine']);return {ty:'assaut',nom:'Défi',txt:'Ta base, tes règles.',h:[o.h,o.h+.6],colosses:o.col,jetons:4,cad:.8,deg:.92,reine:o.reine,sc:sc.sort((a,b)=>a[0]-b[0])}}
class Partie{
  constructor(){this.reg={...REG0,...lire('tlc6-reglages',{}),...lire('tlc7-reglages',{}),...lire('tlc8-reglages',{})};this.ko=false;this.atelier=false;this.prof=lireProfil()||PROFIL0();[this.d,this.g]=this.prof.der;if(!this.ouverte(this.d,this.g)){this.d=0;this.g=0;this.prof.der=[0,0]}else this.avancer();this.part=0;this.etat='charge';this.phase='vague';this.puissance=1;this.zero()}
  zero(){Object.assign(this,{mat:0,matG:0,pr:0,avec:{},tues:0,moi:0,saisies:0,t:0,duree:0,temps:0,h:0,hc:0,gagne:false,arr:0,tuesV:0,encore:0,colo:0,plaques:0,assautN:1,choixT:0,seuilB:SEUIL,libre:false,eauT:0,bonusM:0,enSoute:0,ravit:0,coeur:1,bacs:0,mord:{}});this.finPropre()}
  // Tout ce qui ne doit jamais survivre a une nouvelle mission
  finPropre(){Object.assign(this,{gagne:false,perdue:0,finT:0,dep:0,alC:0,vuMort:0,saisV:0,tm:0});RAPPELS.length=0}
  get(k){return this.reg[k]}
  sauver(){this.ko=!garder('tlc8-profil',this.prof);G_HUD?.alerter(true)}
  get dif(){return DIF[this.d]}
  // Plus la base est grande, moins chaque machine compte : c'est ton arme qui doit faire la difference
  get fd(){return [.60,.42,.30,.22,.18][G_BASE.etat_]*[1,1.7,2.1][this.d]}
  get B(){if(!this.atelier)return BATAILLES[this.g];if(this.etat==='jeu'&&this.dB)return this.dB;return this.dB=defiB(this.prof.atelier.defi)}
  // Etape de la campagne et etat du puits : ils ne reculent jamais, meme quand on rejoue une vieille mission
  get ch(){return this.atelier?4:chapitre(this.front())}
  get ep(){return this.atelier?this.prof.atelier.etat:this.camp.etat}
  // Un etat du puits attend d'etre monte
  // Une sortie refaite affaiblit l'assaut du chapitre : huit pour cent par nid referme de plus, trois fois au plus
  get rejeux(){if(this.atelier||sortie(this.g))return 0;const c=chapitre(this.g)*3;return min(3,max(0,this.faite(this.d,c)-1)+max(0,this.faite(this.d,c+1)-1))}
  get affaibli(){return this.atelier?1/this.dif.m:1-.08*this.rejeux}
  get auCamp(){return this.phase==='camp'&&this.etat==='jeu'}
  get chantier(){return !this.atelier&&this.camp.etat<chapitre(this.front())}
  monter(){if(!this.chantier)return false;if(G_PLAN)G_PLAN.pile.length=0;this.camp.etat++;this.sauver();return true}
  get atelierOuvert(){return [0,1,2].some(d=>this.faite(d,NG-1))}
  get cap(){return plafond(this.d,this.g)}
  // Le defi se joue a la derniere mission de la plus haute difficulte terminee
  get sommet(){for(let d=2;d>0;d--)if(this.faite(d,NG-1))return d;return 0}
  // Nombre d'ouvrages debout d'un genre, et place libre pour un de plus
  place(k,L){const D=DEFENSES[k],N=G_BASE.N,A=L.filter(o=>!o.m),n=f=>A.filter(f).length;return !(D.max&&n(o=>o.k===k)*(D.lot||1)+(D.lot||1)>D.max||D.feu&&n(o=>DEFENSES[o.k].feu)>=N.feu||D.allie&&n(o=>DEFENSES[o.k].allie)>=N.allies)}
  // ---------- Ce qui est ouvert
  ouverte(d,g){return g===0?d===0||(this.prof.fait[(d-1)+'-'+(NG-1)]||0)>0:(this.prof.fait[d+'-'+(g-1)]||0)>0}
  faite(d,g){return this.prof.fait[d+'-'+g]||0}
  // ---------- La classe et ce qu'elle porte. Aucune limite de niveau : tout ce qui est debloque se prend dans toutes les missions
  get cl(){return this.prof.cl}
  get K(){return habit(this.prof.cl)}
  // L'armure : son etat, si elle est arrivee, et ce que coute l'etat suivant
  rang(k){return this.atelier?3:this.prof.arm?.[k]??0}
  armureLa(k){return this.atelier||this.avancee()>=ARMURES[k].des}
  suite(k){const g=this.rang(k),r=ARMURES[k].r[g+1];if(!r||this.atelier)return null;const n=this.avancee();return {r,etat:n<r.des?'ferme':this.camp.mat>=r.prix?'libre':'cher'}}
  monterArmure(k){const s=this.suite(k);if(!s||s.etat!=='libre'||!this.armureLa(k))return false;this.camp.mat-=s.r.prix;this.mat=this.camp.mat;if(G_PLAN)G_PLAN.pile.length=0;this.prof.arm[k]++;this.sauver();return true}
  permise(id){return !!this.prof.armes[id]&&PAR_ID[id].cl===this.prof.cl}
  // Un tableau par emplacement, avec des trous. Jamais vide : au pire, l'equipement de depart
  equipement(){const k=this.prof.cl,n=this.K.emp,E=Array.from({length:n},(_,i)=>{const id=this.prof.eq[k]?.[i];return id&&this.permise(id)&&vaDans(id,k,i)?id:null});if(!E.some(offensive)){this.K.dep.forEach((id,i)=>{E[i]??=id});if(!E.some(offensive))E[0]=this.K.dep[0]}return E}
  // Le Foreur peut porter deux fois la meme arme ; les autres l'echangent de place
  porter(id,i){const k=this.prof.cl;if(!this.permise(id))return false;if(!vaDans(id,k,i)){i=k==='v'?2:3;if(!vaDans(id,k,i))return false}const E=this.equipement(),j=k==='f'?-1:E.indexOf(id);if(j===i)return true;if(j>=0&&vaDans(E[i]||id,k,j))[E[i],E[j]]=[E[j],E[i]];else{if(!E.some((x,q)=>q!==i&&offensive(x))&&!offensive(id))return false;E[i]=id}this.prof.eq[k]=E;this.sauver();return i}
  retirer(i){const k=this.prof.cl,E=this.equipement();if(!E[i]||!E.some((x,q)=>q!==i&&offensive(x)))return false;E[i]=null;this.prof.eq[k]=E;this.sauver();return true}
  classe(k){if(!CLASSES[k]||k===this.prof.cl||!this.armureLa(k))return false;this.prof.cl=k;this.sauver();return true}
  get niveau(){return max(1,...this.equipement().filter(Boolean).map(id=>PAR_ID[id].n))}
  // Au camp : il change de corps et d'armes sur place
  rhabiller(){const J=G_J,x=J.p.x,z=J.p.z,l=J.lacet;J.naitre(x,z,this.cl);J.lacet=l;G_ARMES.armer_(this.equipement().map(id=>id&&[id,{}]),null)}
  avancee(){let n=0;for(let d=0;d<3;d++)for(let g=0;g<NG;g++)if(this.faite(d,g))n=max(n,g+1+d*NG);return n}
  get camp(){return this.atelier?this.prof.atelier:this.prof.camp[this.d]}
  // Mission la plus avancee qui soit ouverte, dans cette difficulte
  front(d=this.d){let g=0;while(g<NG-1&&this.faite(d,g))g++;return g}
  // La mission proposee : si celle-ci est deja faite, la premiere qui ne l'est pas
  avancer(){if(!this.atelier&&this.faite(this.d,this.g))this.g=this.front();if(!this.atelier)this.prof.der=[this.d,this.g];return this.g}
  // ---------- Entre deux missions
  // Le camp au repos : les Baudets travaillent, et l'Essaim attend deja au loin
  rebatir(){const po=G_NAVETTE.posee&&this.camp.soute>0;G_BASE.regler(this.ch,this.ep);this.nettoyer();if(po)G_NAVETTE.reposer();terrasser(this.camp.sol);G_FORT.sale(0,0,120);G_BASE.poser(this.camp.base);this.zero();const B=this.B;this.heure(B.h[0],true);G_ESSAIM.force=this.force();G_CERVEAU.mult=this.dif.m*this.affaibli;
    if(B.ty==='sortie'){for(const q of G_ESSAIM.champs){q.buts=G_FORT.butsFort();q.tout()}G_CERVEAU.preparer(B)}
    G_FORAGE.g=this.g;G_BAUDETS.poster();G_J.naitre(3.6,10.4,this.cl);G_J.lacet=PI+.15;G_ARMES.armer_(this.equipement().map(id=>id&&[id,{}]),null);G_GEANTS?.vider()}
  // ---------- Le camp : on y marche, on consulte, et l'on demarre la foreuse soi-meme
  surPied(o={}){this.etat='jeu';this.phase='camp';this.libre=false;this.mat=this.atelier?0:this.camp.mat||0;if(abs(this.h-this.B.h[0])>.01)this.heure(this.B.h[0],true);this.hc=this.h;this.tE=0;this.lache=1;this.pres=null;const J=G_J;if(o.arme!==false)G_ARMES.armer_(this.equipement().map(id=>id&&[id,this.prof.armes[id]?.e||{}]),this.cap);J.vie=J.vieM;J.degager();G_HUD.ecran('jeu');capturer();this.vaisseauVient()}
  async entrerCamp(o){if(this.occ)return;this.occ=1;try{G_PLAN?.quitter();G_SON.ouvrir();G_SON.revivre();G_SON.aube=0;this.part=1;await G_HUD.noir(1,260);this.part=0;this.etat='titre';this.rebatir();if(o){G_HUD.o=o;G_HUD.ecran('base');G_HUD.noir(0,500);this.vaisseauVient();return}this.surPied();this.accueillir();this.vaisseauVient();await pause(120);G_HUD.noir(0,700)}finally{this.occ=0}}
  // Une phrase a l'arrivee, jamais deux fois la meme dans la journee
  accueillir(){const V=this.vus_??={},p=this.prof,B=this.B;if(!p.parties&&!V.a){V.a=1;G_NAVETTE.venir('part',34,47);apres(1.2,()=>G_HUD.radio('accueil'));apres(11.5,()=>{if(this.auCamp)G_HUD.radio('m1_brief')});return}const k=B.brief;if(k&&!V[k]&&!this.faite(this.d,this.g)){V[k]=1;apres(1.6,()=>{if(this.auCamp)G_HUD.radio(k)})}else if(!V.g1&&this.g>0){V.g1=1;apres(2.5,()=>{if(this.auCamp)G_HUD.radio('geant_1')})}else if(!V.g2&&this.g>3){V.g2=1;apres(2.5,()=>{if(this.auCamp)G_HUD.radio('geant_2')})}else if(!V.c&&this.g>6){V.c=1;apres(2.5,()=>{if(this.auCamp)G_HUD.radio('colere')})}}
  // Le Comptoir achete ce qu'il y a en soute. Il se pose au bord du camp, attend, paie, et repart
  vaisseauVient(){const c=this.camp;if(this.atelier||!(c.soute>0)||G_NAVETTE.la)return;G_NAVETTE.venir('pose',QUAI[0],QUAI[1]);const V=this.vus_??={};if(!V.v){V.v=1;apres(5,()=>{if(this.auCamp&&this.camp.soute>0)G_HUD.radio('vaisseau_pose')})}}
  vendreSoute(auto){const c=this.camp,v=c.soute||0;if(this.atelier||!v)return 0;c.soute=0;c.mat+=v;this.mat=c.mat;if(G_PLAN)G_PLAN.pile.length=0;this.sauver();G_HUD.materiaux(v,1);if(auto)return v;G_SON?.j(SONS.caisse_vendue?'caisse_vendue':'ui_vend',.9);G_HUD.dire('Vendu au Comptoir : +'+nb(v)+' matériaux',3);G_HUD.comptoir();apres(4.5,()=>G_NAVETTE.partir());return v}
  consulter(o){if(!this.auCamp||this.occ)return;this.der_=o;if(o==='batir')G_PLAN.ouvrir();const J=G_J;J.tir=J.tir2=J.vise=false;J.v.set(0,0,0);this.etat='titre';G_HUD.o=o;G_SON.j(SONS.ui_ouvre?'ui_ouvre':'ui_clic');G_HUD.ecran('base')}
  revenir(){if(this.etat==='plan'){this.fermerPlan();return}if(this.etat!=='titre'||this.occ||this.part)return;G_PLAN?.quitter();if(this.atelier){const J=G_J,p=[J.p.x,J.p.z,J.lacet];this.rebatir();J.p.set(p[0],sol(p[0],p[1]),p[1]);J.lacet=p[2]}this.surPied()}
  // ---------- Construire, T : la base vue de haut. En mission, le combat s'arrete le temps de poser
  demanderPlan(){this.veutPlan=1}
  ouvrirPlan(){this.veutPlan=0;if(this.occ)return;if(this.auCamp){this.consulter('batir');return}const J=G_J;if(this.etat!=='jeu'||J.mort||J.saisi)return;if(this.phase!=='vague'||this.gagne){G_SON?.j('ui_refus');return}if(J.pilote){G_SON?.j('ui_refus');G_HUD.dire('Descends du marcheur pour construire',2);return}if(!G_TOURS.liste().length){G_SON?.j('ui_refus');G_HUD.dire('Rien à bâtir pour l’instant. Équerre aura des plans après la première mission',3.4);return}J.tir=J.tir2=J.vise=false;J.visG=0;for(const s of G_ARMES.slots){G_ARMES.couper(s);s.app=true}this.etat='plan';G_PLAN.ouvrir(J.p.x*.6,J.p.z*.6,54);G_HUD.o='batir';G_SON.j(SONS.ui_ouvre?'ui_ouvre':'ui_clic');G_HUD.ecran('base')}
  fermerPlan(){if(this.etat!=='plan')return;G_PLAN.quitter();this.etat='jeu';G_J.degager();G_SON.j('ui_ferme');G_HUD.ecran('jeu');capturer()}
  // La foreuse demarre : la mission choisie commence la ou l'on est, sans ecran noir
  lancerIci(vu){if(!this.auCamp||this.occ)return;const B=this.B,h=this.h;this.vuPar=vu||'';if(this.camp.soute>0){const v=this.vendreSoute(1);if(v)G_HUD.dire('Cargaison vendue à distance : +'+nb(v),3)}G_NAVETTE.partir();if(G_PLAN)G_PLAN.pile.length=0;this.prof.der=[this.d,this.g];this.zero();this.etat='jeu';this.mat=this.atelier?0:this.camp.mat||0;this.h=h;this.hc=B.h[1];this.deja=this.atelier||this.faite(this.d,this.g)>0;if(B.ty!=='sortie'){G_MAREE.vider();G_COLOSSES.vider()}for(const q of G_ESSAIM.champs){q.buts=G_FORT.butsFort();q.tout()}G_J.vie=G_J.vieM;this.lancer(B);G_HUD.V.cx=null;G_HUD.prA=this.total;G_HUD.al={};G_SON.j(SONS.foreuse_demarre?'foreuse_demarre':'foreuse',.9);G_HUD.titreBataille(B.nom,this.atelier?'Sur ta base':(vu?vu+'. ':'')+'Mission '+(this.g+1)+' sur '+NG);this.sauver()}
  // Chaque image, au camp : ce qui est a portee de main
  majCamp(dt){
    const J=G_J,bot=J.bot,R0=(x,z)=>hypot(x-J.p.x,z-J.p.z),E=!bot&&appuye('KeyE'),Ea=!bot&&appuyeA('KeyE')&&!this.lache;let m=null,b=3.9;/* Le batiment des pompes a des murs : on demarre aussi du dehors */if(hypot(J.p.x,J.p.z)<(this.ep>1?10.5:6.2))m={k:this.chantier?'monter':'foreuse',tenir:1};
    for(const c of COMPTOIRS){const d=R0(c.x,c.z);if(d<b){b=d;m=c}}if(!m)for(const k of CLE)if(k!==this.cl&&this.armureLa(k)&&R0(...PORTANTS[k])<1.9)m={k:'armure',cl:k,nom:ARMURES[k].nom};
    const ep=G_EPAVES.pres;if(!m&&ep)m={k:'epave',ep,tenir:1};if(!m&&G_NAVETTE.posee&&this.camp.soute>0&&R0(G_NAVETTE.p.x,G_NAVETTE.p.z)<23)m={k:'vente'};this.pres=m;this.viseE(m?m.k+(m.ep?.fo??''):'');
    // Les gestes qui engagent se maintiennent, et il faut avoir relache E avant
    if(m?.tenir&&E&&!this.lache){this.tE+=dt/(m.k==='epave'?1.1:.8);if(this.tE>1){this.tE=0;this.lache=1;if(m.k==='foreuse')this.lancerIci();else if(m.k==='monter')this.monterIci();else G_EPAVES.fouiller(m.ep)}}else this.tE=max(0,this.tE-dt*3);if(!E)this.lache=0;
    if(this.auCamp&&!this.occ){if(Ea&&m?.k==='vente'){this.lache=1;this.vendreSoute()}else if(Ea&&m?.k==='armure'){this.lache=1;this.enfiler(m.cl)}else if(Ea&&m&&!m.tenir){this.lache=1;this.consulter(m.k)}else if(!bot&&appuyeA('Tab'))this.consulter(this.der_&&this.der_!=='batir'?this.der_:'mission')}J.vie=min(J.vieM,J.vie+dt*2)}
  // Le puits monte d'un etat, sur place : les pieces arrivent sous les yeux, et la foreuse est prete
  async monterIci(){if(this.occ||!this.chantier)return;this.occ=1;const J=G_J,p=[J.p.x,J.p.z,J.lacet];try{this.etat='titre';this.part=1;await G_HUD.noir(1,220);this.part=0;this.monter();this.rebatir();const r=hypot(p[0],p[1])||1,R=max(r,this.ep>1?15:8.5);J.p.set(p[0]/r*R,0,p[1]/r*R);J.p.y=sol(J.p.x,J.p.z);J.lacet=atan2(-J.p.x,-J.p.z);this.surPied();G_HUD.noir(0,300);G_HUD.elever(ETATS[this.camp.etat-1]);G_HUD.dire(ETATS[this.camp.etat].nom+' : c’est monté',3.2)}finally{this.occ=0}}
  viseE(q){if(this.tQ===q)return;this.tQ=q;if(this.tE>0){this.tE=0;this.lache=1}}
  // On quitte une armure pour une autre, devant son portant
  enfiler(k){if(!this.classe(k))return false;const J=G_J;this.rhabiller();G_ARMES.armer_(this.equipement().map(id=>id&&[id,this.prof.armes[id]?.e||{}]),this.cap);G_SON.j(SONS.armure_montee?'armure_montee':'armure',1);G_FX.poussiere(J.p.x,J.p.y,J.p.z,2,6);G_HUD.classeHud();G_HUD.plaque();G_HUD.dire(ARMURES[k].nom+' : '+J.K.etat,2.4);return true}
  // Une ponte de moins : cassee a temps, ou eclose
  ponteTombe(N){if(this.etat!=='jeu'||this.phase!=='vague')return;if(N.ec0){G_HUD.dire('Une ponte a éclos',2)}else{if(!this.atelier&&N.par!=='tour')this.compterPrises(12+4*this.g);G_HUD.dire('Ponte détruite',2)}if(!G_CERVEAU.nids.some(q=>!q.mort)&&!G_CERVEAU.pon?.la&&!G_CERVEAU.eclot)G_HUD.radio('oeufs_finis')}
  pondeuseMorte(){if(this.etat!=='jeu')return;if(!this.atelier)this.compterPrises(400);this.colo++;G_HUD.dire('La pondeuse est morte',3);apres(2,()=>G_HUD.radio('pondeuse_morte'))}
  // A l'ecran titre, il se tient entre le trepied et le camion, face a la montagne
  titre(){this.etat='titre';this.rebatir();G_J.p.set(10.4,sol(10.4,11.0),11.0);G_J.lacet=PI+.30;this.tt=0;G_HUD.ecran('titre')}
  nettoyer(){this.finPropre();G_GEANTS?.vider?.();G_BASE.neufs.length=0;G_ESSAIM.vider();G_MAREE.vider();G_COLOSSES.vider();G_ROBOTS.vider();G_BAUDETS.vider();G_FORAGE.vider();G_NAVETTE.vider();G_CERVEAU.vider();G_CADAVRES.vider();G_MORCEAUX.vider();G_DEBRIS.vider();G_ARMES.vider();G_TOURS.vider();G_FX.vider();for(const g of GEANTS){g.vif=false;g.mo=0;g.et='';g.tomb=0}G_TERRAIN.reinit();G_DECOR?.casseNeuf?.();G_FORT.reinit();G_DECOR?.reinit?.();G_ARMES.douilles.a.fill(0);G_BASE.eau=!this.atelier&&this.faite(this.d,8)?1:0;U.eau.value=G_BASE.eau;for(const q of G_ESSAIM.champs){q.buts=G_FORT.butsFort();q.tout()}G_TEMPS.c=G_TEMPS.v=1;G_TEMPS.t=0;G_SISMIQUE=0;G_SON?.revivre()}
  heure(t,net=false){this.h=this.hc=t;G_CIEL.regler(t);if(net)G_R.fait=false}
  force(plus=0){const k=this.dif.k;return mix(k[0],k[1],this.g/(NG-1))*(1+.12*plus)*(this.atelier?1:this.B.pv||1)}
  // ---------- Une mission
  // Une seule bascule a la fois : un clic pendant un fondu ne peut pas vider une mission qui commence
  async commencer(d=this.d,g=this.g){if(this.occ)return;this.occ=1;try{await this.commencer_(d,g)}finally{this.occ=0}}
  async commencer_(d,g){
    if(this.atelier){d=this.sommet;g=NG-1}if(G_PLAN)G_PLAN.pile.length=0;
    this.d=d;this.g=g;this.prof.der=[d,g];if(!this.atelier)this.camp.etat=max(this.camp.etat,chapitre(g));this.sauver();this.part=1;G_SON.ouvrir();await G_HUD.noir(1,350);this.part=0;if(G_PLAN)G_PLAN.pile.length=0;G_BASE.regler(this.ch,this.ep);this.nettoyer();terrasser(this.camp.sol);if(this.camp.sol?.length)G_FORT.rasteriser(-120,120,-128,128);this.zero();G_BASE.poser(this.camp.base);G_FORT.maj(0);for(const q of G_ESSAIM.champs){q.buts=G_FORT.butsFort();q.tout()}this.deja=this.atelier||this.faite(d,g)>0;const B=this.B;this.etat='jeu';this.mat=this.camp.mat||0;this.heure(B.h[0],true);this.hc=B.h[1];
    const p0=B.sc.find(s=>['terrier','maree','colosses'].includes(s[1])),v0=p0?p0[1]==='terrier'?p0[2]:VOIES[p0[2]].cap:0;G_BAUDETS.poster();G_J.naitre(sin(v0*PI/180)*9,-cos(v0*PI/180)*9,this.cl);G_ARMES.armer_(this.equipement().map(id=>id&&[id,this.prof.armes[id].e]),this.cap);G_J.lacet=angle(PI-v0*PI/180);G_J.tangage=.0;this.lancer(B);G_HUD.ecran('jeu');G_HUD.al={};capturer();G_HUD.titreBataille(B.nom,this.atelier?'Sur ta base':'Mission '+(g+1)+', de '+(g?PROF[g-1]:0)+' à '+PROF[g]+' mètres');await pause(180);G_HUD.noir(0,900);
  }
  lancer(B,plus=0){this.phase='vague';this.duree=0;this.tuesV=0;this.saisV=0;G_CERVEAU.lancer(B,{force:this.force(plus),dif:this.d,plus,mult:this.affaibli});this.prevu=G_CERVEAU.effectif;const T_=B.ty==='sortie'&&!plus?100:B.sc[B.sc.length-1][0]+13;plus?G_FORAGE.prolonger(T_):G_FORAGE.debuter(this.g,T_);const part=this.atelier?0:MAT[this.g]*this.dif.mat*(this.deja?REJOUE:1)*(plus?.25:1);this.matT=part;this.bacN=max(3,round(T_/12.5*max(1,G_BASE.N.baudets-(G_BASE.N.baudets>4?2:1))));this.bacV=part*.6/this.bacN;this.bacs=0;this.livre0=0;this.finM=part*.4;G_SON.jouerPonct('mus_montee')}
  // ---------- Ce que rapportent les Baudets : un bac pose, des materiaux tout de suite
  livrer(x,y,z){if(this.etat!=='jeu'||this.phase!=='vague')return;G_BAUDETS.livres++;if(this.atelier)return;this.bacs++;if(this.bacs>this.bacN)return;const v=this.bacV;this.mat+=v;this.matG+=v;this.livre0+=v;G_HUD.materiaux(v);G_SON?.a(SONS.livraison?'livraison':'gravats',x,y,z,.7)}
  // La navette depose le reste, selon ce qui tient encore debout. Jamais moins de la moitie de ce qui etait promis
  solde(){const c=lim((G_FORT.coeur-SEUIL)/(1-SEUIL),0,1);return max(this.finM*(.35+.65*c),this.matT*.5-this.livre0)}
  // Minerai et carcasses vont en soute : c'est le vaisseau du Comptoir qui les paie, au camp
  ravitaille(){if(this.atelier||this.ravit)return;this.ravit=1;const v=round(this.solde());this.bonusM+=v;this.enSoute=(this.enSoute||0)+v}
  // ---------- Les prises : seules comptent celles faites de ta main
  // Les tourelles et les allies du camp n'en font pas gagner. Un poste appele par le Convoyeur, si : c'est son arme. En revanche, toute mort paie ses appels
  gain(e,par){const p=POIDS[e]||1;G_ARMES.crediter(p*(par==='colosse'?.5:1));if(this.atelier||par&&par!=='poste')return;this.compterPrises(p)}
  compterPrises(n){this.pr+=n;const id=G_ARMES.auteur||G_ARMES.a?.id,t=this.total;if(id)this.avec[id]=(this.avec[id]||0)+n;const s=PRISES_CL[this.cl].find(a=>!this.prof.armes[a.id]&&a.pr>t-n&&a.pr<=t);if(s)G_HUD.contrat(s)}
  // Prises comptees, celles de la mission comprises, et prochaine arme encore hors de portee
  get total(){return this.prof.prises[this.prof.cl]+(this.etat==='titre'?0:this.pr)}
  get suivante(){const t=this.total;return PRISES_CL[this.cl].find(a=>!this.prof.armes[a.id]&&a.pr>t)||null}
  // Armes gagnees dans cette mission, si on en revient
  get promises(){const t=this.total;return PRISES_CL[this.cl].filter(a=>!this.prof.armes[a.id]&&a.pr<=t)}
  assaut(n,t){this.assautN=n;G_HUD.dire('Vague '+n+' sur '+t,2.4);G_SON.jouerPonct('mus_montee');G_HUD.radio(n===t?'vague_3':'vague_2')}
  // Entamer la reserve qui attend au loin compte dans les morts
  tueReserve(){this.tues++}
  tue(k){this.tues+=k;this.tuesV+=k}
  plaque(){this.plaques++}
  bonus(n){this.compterPrises(n)}
  // Sa prime suit ta part du travail : entiere des la moitie des degats
  colosseMort(c,o){if(this.gagne||this.etat!=='jeu'||this.phase==='camp')return;this.colo++;this.prof.colosses++;const n=round(P_COLOSSE*min(1,2*c.moi/max(1,c.moi+c.eux)));if(!this.atelier&&n)this.compterPrises(n);G_HUD.dire('Colosse abattu',2)}
  // Le camp est mordu : on dit quoi, une fois de temps en temps
  mordu(e){if(this.phase!=='vague'||this.etat!=='jeu')return;const k=e.nom.startsWith('puits')?'puits':e.nom==='roulotte'?'roulotte':e.nom==='camion_9'?'camion':'citerne',t=this.temps;if(t-(this.mord[k]??-99)>26){this.mord[k]=t;G_HUD.alerte(k==='puits'?'mordu_puits':'mordu_camp')}}
  arrache(par){this.arr++;G_HUD.dire(par==='poignard'?'Libéré au couteau':'Libéré',1.6)}
  peutSaisir(){return this.etat==='jeu'&&!this.gagne&&this.phase==='vague'&&(this.saisV||0)<2&&this.saisies<4&&this.g>1&&this.duree>22&&random()<.20}
  perdu(){if(this.etat!=='jeu'||this.gagne)return;this.etat='mort';this.tm=0;this.compter()}
  // Tomber : la moitie des prises et des materiaux livres, aucune revision
  compter(){const p=this.prof;this.sauve=[0,0];this.debl=[];if(this.etat==='mort'&&!this.atelier){const c=this.camp,k=round(this.matG*TOMBE),q=floor(this.pr*TOMBE);c.mat+=k;if(this.enSoute>0)c.soute=(c.soute||0)+round(this.enSoute*TOMBE);this.verser(q);this.sauve=[k,q];this.debl=this.debloquer()}p.tues+=this.tues;p.parties++;p.temps+=round(this.temps);this.sauver()}
  // Toute arme dont le nombre de prises est atteint entre dans le profil
  debloquer(){const p=this.prof,L=[];for(const a of PAR_PRISES)if(a.pr<=p.prises[a.cl]&&!p.armes[a.id]){L.push({...recevoir(p,{id:a.id,e:jet(a,max(a.n,this.cap),.05)}),prem:1});const E=p.eq[a.cl],i=Array.from({length:CLASSES[a.cl].emp},(_,q)=>q).find(q=>!E[q]&&vaDans(a.id,a.cl,q));if(i!==undefined)E[i]=a.id}return L.sort((a,b)=>(PAR_ID[a.id].cl===p.cl?0:1)-(PAR_ID[b.id].cl===p.cl?0:1))}
  // Les prises vont en entier a la classe jouee, et pour quatre dixiemes aux trois autres
  verser(q){const p=this.prof;for(const k of CLE)p.prises[k]+=round(k===p.cl?q:q*PARTAGE)}
  reineMorte(){if(this.etat!=='jeu'||this.gagne||G_FORT.coeur<this.seuilB)return;if(!this.atelier)this.compterPrises(P_REINE);this.gagne=true;this.finT=0;this.hc=10.8;G_CERVEAU.sc.length=0;G_CERVEAU.file.length=0;G_CERVEAU.sapes.length=0;if(G_J.saisi)G_J.liberer('tir');for(const c of G_COLOSSES.L)if(c.vif)apres(hasard(.8,3.4),()=>c.mourir())}
  // ---------- La mission est tenue : remonter, ou forer encore
  tenue(){if(this.phase==='vague'&&G_FORT.coeur<this.seuilB)return;if(this.atelier){this.victoire();return}this.phase='choix';this.apaiser();$('annonce').style.opacity=0;this.choixT=0;this.tE=0;this.lache=1;this.ravit=0;if(this.B.laisser&&!G_CERVEAU.nids.length){const D=G_COLOSSES.L.find(c=>c.vif&&c.fige===2);if(D&&!this.deja){this.compterPrises(40);apres(2.5,()=>G_HUD.radio('m5_fin'));G_HUD.dire('Il dort toujours : +40 prises',3)}}G_SON.jouerPonct('mus_tenue');G_SON.j('vague_tenue');G_J.vie=min(G_J.vieM,ceil(G_J.vie-1e-4)+1);G_ARMES.remplir();if(sortie(this.g)){if(!this.B.laisser||this.deja)G_HUD.radio(this.g===0&&!this.deja?'m1_fin':'nettoye')}else G_HUD.radio(this.encore?'tenue_2':'tenue_1')}
  // L'eau jaillit : plus rien ne presse, on regarde
  source(){if(G_FORT.coeur<this.seuilB)return;this.phase='eau';this.eauT=0;this.apaiser();G_FORAGE.jaillir(11);G_HUD.radio('m9_eau');G_SON.jouerPonct('mus_aube');for(const c of G_COLOSSES.L)if(c.vif)apres(hasard(.5,3),()=>c.mourir());apres(7.5,()=>{if(this.etat==='jeu')G_HUD.radio('m9_fin')})}
  // Les dernieres se replient, les projectiles s'eteignent : personne ne meurt en choisissant
  apaiser(){const E=G_ESSAIM;for(let i=0;i<E.n;i++)if(fEt[i]===1||fEt[i]===2){if(random()<.5)G_FX.poussiere(fX[i],fY[i],fZ[i],2,5);fEt[i]=0;fPor[i]=0;E.libres.push(i)}E.crachats.length=E.flaques.length=E.jetons.length=0;G_CERVEAU.porteuses.length=0;for(let k=G_ARMES.pr.length-1;k>=0;k--)if(G_ARMES.pr[k].ty==='bolide')G_ARMES.pr.splice(k,1)}
  tenirEncore(){if(this.phase!=='choix'||sortie(this.g)&&!this.atelier||this.encore>=ENCORE_MAX)return;if(!this.ravit)this.ravitaille();this.seuilB=max(.05,min(SEUIL,G_FORT.coeur-.10));this.encore++;this.lancer({...this.B,sc:encoreSc(this.g,this.encore)},this.encore);G_HUD.titreBataille('Encore une armée','Par le même côté')}
  partir(){if(this.phase!=='choix')return;this.victoire()}
  victoire(){if(!this.atelier&&!this.ravit)this.ravitaille();this.etat='butin';this.compter();if(this.atelier){this.recu=[];this.bilanB=null;G_BASE.neufs.length=0;this.sauver();G_HUD.ecran('butin');return}const p=this.prof,k=this.d+'-'+this.g,ch0=chapitre(this.front());p.fait[k]=(p.fait[k]||0)+1;this.encaisser();this.verser(this.pr);this.ch0=ch0;const L=this.debloquer(),neufs=new Set(L.map(r=>r.id));
    // L'armurier revise les armes dont tu t'es servi : au moins un dixieme des prises avec elle. La plus utilisee passe deux fois, puis trois, dans les grandes missions
    const E=[...new Set(this.equipement())].filter(id=>id&&!neufs.has(id)),T_=max(1,Object.values(this.avec).reduce((a,b)=>a+b,0)),S=E.filter(id=>(this.avec[id]||0)>=T_*.10||FAM[PAR_ID[id].f].passif||(G_ARMES.usage[id]||0)>(PAR_ID[id].f==='bouclier'?5:0)).sort((a,b)=>(this.avec[b]||0)-(this.avec[a]||0));S.forEach((id,i)=>{p.armes[id].u=(p.armes[id].u||0)+round(this.avec[id]||0);const n=1+(i?0:(this.g>5?1:0)+(this.g>11?1:0));for(let q=0;q<n;q++)L.push(recevoir(p,{id,e:jet(PAR_ID[id],this.cap,.06*this.encore)}))});
    // Chaque prolongation ameliore a coup sur l'arme principale
    for(let q=0;q<this.encore;q++){const id=S.find(id=>etoiles(p.armes[id].e)<etMax(PAR_ID[id]));if(id)L.push({...assurer(p,recevoir(p,{id,e:jet(PAR_ID[id],this.cap,.2)})),sur:1})}
    this.recu=L;this.sauver();G_HUD.ecran('butin')}
  // Les comptes : ce qui a ete livre, et l'etat de la base
  encaisser(){const c=this.camp,g=this.g;for(const o of G_BASE.neufs)c.base.push(o);while(c.base.length>OUV_MAX){const i=c.base.findIndex(o=>o.m);c.base.splice(i<0?0:i,1)}
    G_BASE.neufs.length=0;const b=G_BASE.bilan(c.base);for(const o of G_BASE.orphelins(c.base)){o.m=1;b.tient--;b.tombe++}c.mat=max(0,round(this.mat));c.soute=(c.soute||0)+(this.enSoute||0);this.bilanB={gagne:round(this.matG),soute:this.enSoute||0,tient:b.tient,tombe:b.tombe,baudets:G_BAUDETS.total-G_BAUDETS.debout}}
  // Relever un ouvrage a terre, a moitie prix ; vendre, a sept dixiemes
  relever(o){const v=ceil(DEFENSES[o.k].prix/2);if(!o.m||this.camp.mat<v||!this.atelier&&!this.place(o.k,this.camp.base))return false;this.camp.mat-=v;delete o.m;if(o.g)o.g=2;if(G_BASE.orphelins(this.camp.base).includes(o)){o.m=1;this.camp.mat+=v;return false}this.sauver();return true}
  // Ce que rapporte un ouvrage : moins cher s'il vient d'un plan repris, puisqu'on ne l'a paye qu'a moitie
  valeur(o){return round(DEFENSES[o.k].prix*(o.m?o.g?0:.1:o.g?.35:.7))}
  vendre(o){const c=this.camp,i=c.base.indexOf(o);if(i<0)return false;c.base.splice(i,1);if(!this.atelier)c.mat+=this.valeur(o);this.sauver();return true}
  // ---------- Construire en pleine mission
  offre(k,L=null,mat=this.mat){const D=DEFENSES[k];if(this.atelier){const n=L?L.length:this.camp.base.length+G_BASE.neufs.length;return {etat:n>=OUV_MAX||D.allie&&(L?L.filter(o=>DEFENSES[o.k].allie).length:G_ROBOTS.compte())>=NROB||D.feu&&(L?L.filter(o=>DEFENSES[o.k].feu).length:G_TOURS.feux)>=22?'plein':'libre',prix:0,des:0}}const n=this.avancee(),N=G_BASE.N,q=L?0:G_TOURS.compte(k),feu=L?0:G_TOURS.feux,al=L?0:G_ROBOTS.compte();return {etat:n<D.des||D.allie&&!N.allies?'ferme':L&&!this.place(k,L)||(L?L.filter(o=>!o.m).length:this.camp.base.length+G_BASE.neufs.length)>=OUV_MAX||D.max&&q+(D.lot||1)>D.max||D.feu&&feu>=N.feu||D.allie&&al>=N.allies?'plein':mat>=D.prix?'libre':'cher',prix:D.prix,des:D.des}}
  // ---------- Chaque image
  maj(dt,dr){
    if(this.etat==='titre'){this.tt+=dr;return}if(this.etat!=='jeu'&&this.etat!=='mort')return;if(this.phase==='camp'){if(this.etat==='jeu')this.majCamp(dt);else{this.tm+=dr;if(this.tm>5.2&&!this.vuMort){this.vuMort=1;G_HUD.ecran('mort')}}return}this.temps+=dt;const J=G_J;
    // En mission aussi, une epave se fouille
    if(this.phase==='vague'&&this.etat==='jeu'&&!J.bot){const ep=G_EPAVES.pres;if(ep&&appuye('KeyE')&&!J.saisi&&!J.mort){this.tE=(this.tE||0)+dt/1.1;if(this.tE>1){this.tE=0;G_EPAVES.fouiller(ep)}}else this.tE=max(0,(this.tE||0)-dt*3)}
    if(this.gagne){this.finT+=dt;for(let k=0;k<ceil(G_ESSAIM.n*dt/5);k++){const i=floor(random()*G_ESSAIM.n);if(fEt[i]===1)G_ESSAIM.mourir(i,{genre:'arc',pousse:1})}for(let k=0;k<ceil(G_MAREE.n*dt/4);k++){const i=floor(random()*G_MAREE.n);if(G_MAREE.B[i*4+3]>.5)G_MAREE.oter(i)}if(this.finT>4.5&&!this.dep){this.dep=1;G_NAVETTE.venir('livre',-27,17);G_SON.jouerPonct('mus_aube');G_SON.aube=1;G_HUD.radio('reine_morte');apres(6,()=>{if(this.etat==='jeu')G_HUD.radio('victoire')})}if(this.finT>15&&this.etat==='jeu')this.victoire()}
    // La mission finit quand le forage est au bout et que plus rien ne bouge
    else if(this.phase==='vague'){this.duree+=dt;if(G_CERVEAU.fini&&this.etat==='jeu'&&!J.saisi&&(this.B.ty==='sortie'||G_FORAGE.p>=1||this.duree>G_FORAGE.T*3)){if(this.B.eau&&!this.deja&&!this.encore&&!this.eauT)this.source();else this.tenue()}}
    else if(this.phase==='eau'&&this.etat==='jeu'){this.eauT+=dt;U.eau.value=min(1,U.eau.value+dt*.12);if(this.eauT>12)this.tenue()}
    else if(this.phase==='choix'&&this.etat==='jeu'){this.choixT+=dt;J.vie=max(J.vie,1);const E=!J.bot&&appuye('KeyE'),ep=G_EPAVES.pres;this.viseE(ep?'e'+ep.fo:'r');if(!J.bot&&(appuyeA('Enter')||appuyeA('NumpadEnter')))this.tenirEncore();else if(E&&!this.lache){this.tE+=dt/(ep?1.1:.7);if(this.tE>1){this.tE=0;this.lache=1;ep?G_EPAVES.fouiller(ep):this.partir()}}else this.tE=max(0,this.tE-dt*3);if(!E)this.lache=0}
    if(this.etat==='mort'){this.tm+=dr;if(this.tm>5.2&&!this.vuMort){this.vuMort=1;G_HUD.ecran('mort')}}else this.vuMort=0;
    // Le puits et la caravane : sous le seuil, il n'y a plus rien a garder
    if(this.etat==='jeu'&&!this.gagne&&this.phase==='vague'){this.pc=(this.pc||0)-dt;if(this.pc<0){this.pc=.35;const c=this.coeur=G_FORT.coeur,u=(c-this.seuilB)/(1-this.seuilB);if(c<this.seuilB){this.etat='mort';this.tm=0;this.perdue=1;this.compter();G_SON.mourir();G_HUD.dire('Le camp est perdu',4);G_HUD.radio('camp_perdu')}else if(u<.45&&!this.alC){this.alC=1;G_HUD.radio('camp_bas')}}}else if(this.phase!=='vague')this.coeur=G_FORT.coeur;
    this.th=(this.th||0)-dt;if(this.th<0&&abs(this.hc-this.h)>.004){this.th=.9;const p=lim((this.hc-this.h)*.03,-.12,.03);this.h+=abs(this.hc-this.h)<.02?this.hc-this.h:max(p,.004);G_CIEL.douce(this.h)}
  }
  pauser(){if(this.etat!=='jeu')return;this.etat='pause';G_J.visG=0;G_J.tir=G_J.tir2=false;for(const s of G_ARMES.slots){G_ARMES.couper(s);s.app=true}G_HUD.ecran('pause')}
  relancer(){this.etat='jeu';G_HUD.ecran('jeu');capturer()}
  async campagne(){this.avancer();this.sauver();await this.entrerCamp()}
  // ---------- Sauvegarde en texte
  exporter(){return btoa(unescape(encodeURIComponent(JSON.stringify(this.prof))))}
  // Ce que contient un texte colle, avant de rien remplacer
  examiner(t){try{const p=JSON.parse(decodeURIComponent(escape(atob(t.trim()))));return profilEntier(p)?nettoyerProfil(p):null}catch{return null}}
  bilan(p=this.prof){const a=Object.keys(p.armes);const q=(n,x)=>n+' '+x.split(' ').map(m=>m+(n>1?'s':'')).join(' ');return q(a.length,'arme')+', '+q(a.reduce((s,id)=>s+etoiles(p.armes[id].e),0),'étoile')+', '+q(Object.keys(p.fait).length,'mission gagnée')}
  importer(t){return this.remplacer(this.examiner(t))}
  get avant(){return nettoyerProfil(lire('tlc8-profil-avant',null))}
  remplacer(p){G_PLAN?.quitter();if(this.etat!=='titre'||this.occ||!p)return false;let a=null;try{a=localStorage.getItem('tlc8-profil-avant')}catch{}if(!garder('tlc8-profil-avant',this.prof))return false;if(!garder('tlc8-profil',p)){/* Refuse : les deux anciennes sauvegardes reviennent */try{a===null?localStorage.removeItem('tlc8-profil-avant'):localStorage.setItem('tlc8-profil-avant',a)}catch{}garder('tlc8-profil',this.prof);return false}if(G_PLAN)G_PLAN.pile.length=0;this.prof=p;[this.d,this.g]=p.der;this.atelier=false;if(!this.ouverte(this.d,this.g))this.d=this.g=0;this.prof.der=[this.d,this.g];this.sauver();this.rebatir();return true}
}
// Apres Echap, le navigateur refuse la souris pendant une seconde. Un refus peut arriver par promesse, par evenement ou en silence :
// on ne se fie donc qu'au resultat, et on redemande quelques fois avant de l'expliquer au joueur
let refus=0,attenteP=0;
const demander=async o=>{await $('vue').requestPointerLock?.(o)},capturer=(k=0)=>{if(DEV.ROBOT)return;$('vue').focus();demander({unadjustedMovement:true}).catch(()=>demander()).catch(()=>{});clearTimeout(attenteP);attenteP=setTimeout(()=>{if(capture||G_P?.etat!=='jeu')return;refus++;if(k<4)capturer(k+1)},500)},liberer_=()=>document.exitPointerLock?.();
document.addEventListener('pointerlockchange',()=>{capture=document.pointerLockElement===$('vue');if(capture){refus=0;clearTimeout(attenteP)}souris.dx=souris.dy=0;if(!capture){souris.g=souris.d=false;touches.clear();if(G_P?.etat==='jeu'&&!DEV.ROBOT)G_P.pauser()}});

// ===== 100-son.js
// Le melange sonore : chaque son vient d'un endroit, traverse l'air, rebondit sur la falaise. La peur s'entend avant de se voir.
const VOIX_LIM=64;
class Son{
  constructor(){this.t={};this.pret=0;this.voix=0;this.dern={};this.boucles={};this.vol=.85;this.mus=.75;this.et=0;this.mu={};this.danger=0;this.calmeT=0;this.pasT=0;this.strT=2;this.mandT=1;this.mort=0;this.menace=20}
  // Le decodage n'attend pas le premier clic : seul le depart du son en a besoin
  async preparer(suivi){const o=new OfflineAudioContext(2,48000,48000),L=[];for(const [k,s] of Object.entries(SONS))s.octets.forEach((b,i)=>L.push([k,i,b]));let n=0;await Promise.all(L.map(async([k,i,b])=>{try{(this.t[k]??=[])[i]=await o.decodeAudioData(b)}catch(e){console.warn('son illisible',k,i)}suivi?.(++n/L.length)}));for(const k in this.t){this.t[k]=this.t[k].filter(Boolean);if(!this.t[k].length)delete this.t[k]}for(const k in SONS)SONS[k].octets=null;this.pret=1}
  ouvrir(){
    if(this.c){this.c.resume();return}const c=this.c=new AudioContext({latencyHint:'interactive',sampleRate:48000}),G=(v,...vers)=>{const g=c.createGain();g.gain.value=v;for(const d of vers)g.connect(d);return g};
    const lim_=c.createDynamicsCompressor();Object.assign(lim_.threshold,{value:-9});lim_.knee.value=8;lim_.ratio.value=9;lim_.attack.value=.003;lim_.release.value=.16;this.maitre=G(this.vol,lim_);lim_.connect(G(.82,c.destination));
    // Etouffement apres une explosion proche : tout le monde exterieur passe par ce filtre
    this.voile=c.createBiquadFilter();this.voile.type='lowpass';this.voile.frequency.value=20000;this.voile.Q.value=.3;this.voile.connect(this.maitre);this.monde=G(1,this.voile);this.duck=G(1,this.monde);this.casque=G(1,this.maitre);this.bmus=G(this.mus,this.maitre);
    // Le bus des armes evite le compresseur general, qui mangeait le debut des tirs : une saturation douce arrondit seulement les cretes
    {const w=c.createWaveShaper(),q=new Float32Array(4097);for(let i=0;i<4097;i++){const x=(i/2048-1)*1.5,a=abs(x);q[i]=sign(x)*(a<.72?a:.72+.28*tanh((a-.72)/.28))}w.curve=q;w.oversample='2x';const e=G(1/1.5,w);this.armesB=G(1,e);this.armesV=G(this.vol*.92,c.destination);w.connect(this.armesV)}
    // Reverberation de la vallee : echos de la falaise, puis une longue queue sombre
    const n=c.sampleRate*3|0,ir=c.createBuffer(2,n,c.sampleRate);for(let q=0;q<2;q++){const d=ir.getChannelData(q);let a=0;for(let i=0;i<n;i++){const t=i/c.sampleRate,e=(exp(-t*2.6)*.55+exp(-t*9)*.5)*(t<.018?0:1),k=lim(.42-.36*min(1,t*.9),.05,1);a+=((random()*2-1)-a)*k;d[i]=a*e}for(const [t,v] of q?[[.112,.5],[.243,.34],[.41,.18]]:[[.108,.46],[.25,.38],[.43,.16]]){const o=t*c.sampleRate|0;for(let i=0;i<900;i++)d[o+i]+=(random()*2-1)*v*exp(-i/190)*.7}}
    this.rev=c.createConvolver();this.rev.buffer=ir;this.revG=G(.42,this.voile);this.rev.connect(this.revG);this.musique();
  }
  regler(v,m){this.vol=v;this.mus=m;if(this.c){this.maitre.gain.setTargetAtTime(v,this.c.currentTime,.05);this.armesV.gain.setTargetAtTime(v*.92,this.c.currentTime,.05);this.bmus.gain.setTargetAtTime(m,this.c.currentTime,.05)}}
  // ---------- Sons places dans l'espace
  a(nom,x,y,z,gain=1,haut=1,loin=1){
    if(!this.c||!this.pret)return;const s=SONS[nom],L=this.t[nom];if(!L)return;const p=G_R.cam.position,dx=x-p.x,dy=y-p.y,dz=z-p.z,d=hypot(dx,dy,dz),po=(s.portee||120)*loin;if(d>po*1.15)return;const m=.10*po,at=(m/(m+max(0,d-m*.5)))*(1-rampe(d,po*.6,po*1.15)),g=s.gain*gain*at;if(g<.012)return;
    const t=this.c.currentTime,k=nom,av=this.dern[k]||(this.dern[k]={t:0,n:0,g:0}),ec=g>av.g*1.4?.012:s.duree<.5?.028:.045;if(t-av.t<ec||av.n>(s.duree>1.5?5:9)||this.voix>VOIX_LIM&&g<.25)return;av.t=t;av.g=g;
    const b=choix(L);if(!b)return;const n=this.c.createBufferSource();n.buffer=b;n.playbackRate.value=haut*hasard(.94,1.06)*(G_TEMPS.v<.9?mix(.62,1,G_TEMPS.v):1);const f=this.c.createBiquadFilter();f.type='lowpass';f.frequency.value=max(420,19000*exp(-d/(po*.30+20)));const v=this.c.createGain();v.gain.value=g;const an=this.c.createStereoPanner(),e=G_R.cam.matrixWorld.elements,ds=max(d,.01),l=(dx*e[0]+dy*e[1]+dz*e[2])/ds;an.pan.value=lim(l*.86*rampe(d,.4,4),-.92,.92);
    n.connect(f);f.connect(v);v.connect(an);an.connect(this.duck);const r=this.c.createGain();r.gain.value=.12+.5*rampe(d,10,140);an.connect(r);r.connect(this.rev);n.start(t+min(.65,d/340));this.voix++;av.n++;n.onended=()=>{this.voix--;av.n--;an.disconnect();r.disconnect()};
  }
  // ---------- Sons du joueur, au centre
  j(nom,gain=1,haut=1,num=-1){
    if(!this.c||!this.pret)return;const s=SONS[nom],L=this.t[nom];if(!L)return;const t=this.c.currentTime,av=this.dern['j'+nom]||(this.dern['j'+nom]={t:0});if(t-av.t<.022&&num<0)return;av.t=t;const n=this.c.createBufferSource();n.buffer=num>=0?L[num%L.length]:choix(L);n.playbackRate.value=haut*(num>=0?1:hasard(.97,1.03))*(G_TEMPS.v<.9?mix(.62,1,G_TEMPS.v):1);const v=this.c.createGain();v.gain.value=s.gain*gain;n.connect(v);v.connect(nom.startsWith('ui_')||s.portee===0?this.casque:this.monde);if(/^(roquette|rail|onde|explo|cor)/.test(nom)){const r=this.c.createGain();r.gain.value=.30;v.connect(r);r.connect(this.rev)}n.start();this.voix++;n.onended=()=>{this.voix--;v.disconnect()};
    if(/^(rail|roquette|onde|foudre_fin)$/.test(nom))this.baisser(.45,.25);return n;
  }
  // ---------- Un tir du joueur : la prise, un grave qui tombe, l'echo du dehors. Le reste du monde s'efface un instant
  tir(nom,B,h=1){if(!this.c||!this.pret)return;let L=this.t[nom];if(!L){nom={carabine:'precision',chasse:'dispersion',pistolet_lourd:'pistolet'}[nom]||'fusil';L=this.t[nom];if(!L)return}const c=this.c,t=c.currentTime,s=SONS[nom],D=this.derV??={};let i=floor(random()*L.length);if(L.length>1&&i===D[nom])i=(i+1)%L.length;D[nom]=i;const n=c.createBufferSource(),v=c.createGain(),r=c.createGain();n.buffer=L[i];n.playbackRate.value=h*(G_TEMPS.v<.9?mix(.62,1,G_TEMPS.v):1);v.gain.value=s.gain*B.g*1.12;n.connect(v);v.connect(this.armesB);r.gain.value=.20;v.connect(r);r.connect(this.rev);n.start(t);this.voix++;n.onended=()=>{this.voix--;v.disconnect();r.disconnect()};
    if(B.sub){const o=c.createOscillator(),g=c.createGain(),d=.085+.06*B.sub;o.frequency.setValueAtTime(158*h,t);o.frequency.exponentialRampToValueAtTime(47,t+d);g.gain.setValueAtTime(.0001,t);g.gain.linearRampToValueAtTime(.50*B.sub,t+.0025);g.gain.exponentialRampToValueAtTime(.0008,t+d+.07);o.connect(g);g.connect(this.armesB);o.start(t);o.stop(t+d+.09);o.onended=()=>g.disconnect()}
    if(B.q&&t-(D.q||0)>.07){D.q=t;this.j(B.q,B.qv);const a=G_J.camDir;if(SONS.queue_defile&&a.x>.55&&G_J.p.x>-40)this.j('queue_defile',B.qv*.8*rampe(a.x,.55,.9))}if(B.b<1)this.baisser(B.b,.06)}
  // La voix de Mado : bande etroite, un peu saturee, precedee d'un gresillement. Une phrase chasse la precedente
  parler(id){if(!this.c||!this.pret)return;if(this.dit){try{this.dit.stop()}catch(e){}this.dit=null}const c=this.c,t=c.currentTime,di=/^(cal|equ|com)_/.test(id||''),o=k=>{const b=di?null:this.t[k]?.[0];if(!b)return null;const n=c.createBufferSource(),g=c.createGain();n.buffer=b;g.gain.value=(SONS[k].gain||1)*.8;n.connect(g);g.connect(this.casque);return n},a=o('radio_ouvre');if(a)a.start(t);else if(!di)this.j('etincelle',.12,2);const L=id&&this.t['voix_'+id];if(!L)return;
    if(!this.radioF){const h=c.createBiquadFilter(),b=c.createBiquadFilter(),m=c.createBiquadFilter(),w=c.createWaveShaper(),g=c.createGain(),q=new Float32Array(1024);h.type='highpass';h.frequency.value=380;b.type='lowpass';b.frequency.value=3400;m.type='peaking';m.frequency.value=1700;m.gain.value=5;m.Q.value=.8;for(let i=0;i<1024;i++){const x=i/511.5-1;q[i]=Math.tanh(x*2.4)*.62}w.curve=q;g.gain.value=1.15;this.ana=c.createAnalyser();this.ana.fftSize=256;this.anD=new Uint8Array(256);g.connect(this.ana);h.connect(w);w.connect(m);m.connect(b);b.connect(g);g.connect(this.casque);this.radioF=h}
    const n=this.dit=c.createBufferSource(),v=c.createGain();n.buffer=L[0];v.gain.value=SONS['voix_'+id].gain||1;n.connect(v);v.connect(di?this.casque:this.radioF);n.start(t+.16);const d=n.buffer.duration;this.bmus.gain.setTargetAtTime(this.mus*.55,t,.12);this.bmus.gain.setTargetAtTime(this.mus,t+d+.2,.4);{const m=this.monde.gain;m.cancelScheduledValues(t);m.setTargetAtTime(.60,t+.08,.09);m.setTargetAtTime(1,t+d+.12,.35)}const f=o('radio_ferme');if(f)f.start(t+d+.18)}
  niveau(){if(!this.ana)return 0;this.ana.getByteTimeDomainData(this.anD);let m=0;for(const v of this.anD)m=max(m,abs(v-128));return m/128}
  baisser(v,d){const g=this.duck.gain,t=this.c.currentTime;g.cancelScheduledValues(t);g.setValueAtTime(min(g.value,v),t);g.linearRampToValueAtTime(1,t+d+.3)}
  // Les oreilles sifflent : le monde devient sourd, puis les milliers de pattes reviennent
  etouffer(f=1){if(!this.c||f<.15)return;const t=this.c.currentTime,q=this.voile.frequency;q.cancelScheduledValues(t);q.setValueAtTime(mix(5000,420,f),t);q.setValueAtTime(mix(5000,420,f),t+.35*f);q.exponentialRampToValueAtTime(20000,t+.9+2.1*f);if(f>.45)this.j('acouphene',f*.9)}
  mourir(){if(!this.c)return;const t=this.c.currentTime;this.voile.frequency.cancelScheduledValues(t);this.voile.frequency.setTargetAtTime(900,t,.6);this.mort=1;this.jouerPonct('mus_defaite')}
  revivre(){if(this.c)for(const n of this.ponct||[])if(!n.fin){const t=this.c.currentTime;n.volume.gain.setTargetAtTime(0,t,.22);try{n.stop(t+1.2)}catch(e){}}this.ponct=[];this.mort=0;this.aube=0;this.danger=0;this.peur=0;this.pr=0;this.lo=0;for(const b of Object.values(this.boucles))b.c=0;if(this.c){this.voile.frequency.cancelScheduledValues(0);this.voile.frequency.setTargetAtTime(20000,this.c.currentTime,.1)}}
  // ---------- Boucles : il suffit de les redemander a chaque image ; sans demande elles s'eteignent
  boucle(nom,v=1,haut=1,pan=0){const b=this.boucles[nom]||(this.boucles[nom]={v:0});b.c=max(b.c||0,v);b.h=haut;b.p=pan}
  tenirBoucles(dt){for(const [k,b] of Object.entries(this.boucles)){const c=b.c||0;b.c=0;b.v+=(c-b.v)*vers(c>b.v?16:7,dt);if(b.v>.004&&!b.n&&this.t[k]?.[0]){const n=b.n=this.c.createBufferSource();n.buffer=this.t[k][0];n.loop=true;b.g=this.c.createGain();b.g.gain.value=0;b.q=this.c.createStereoPanner();n.connect(b.g);b.g.connect(b.q);b.q.connect(SONS[k].portee===0?this.casque:this.monde);n.start(0,random()*n.buffer.duration*.9)}
      if(b.n){const t=this.c.currentTime;b.g.gain.setTargetAtTime(b.v*SONS[k].gain,t,.03);b.n.playbackRate.setTargetAtTime((b.h||1)*(G_TEMPS.v<.9?mix(.6,1,G_TEMPS.v):1),t,.04);b.q.pan.setTargetAtTime(b.p||0,t,.08);if(b.v<.003){b.n.stop();b.n.disconnect();b.g.disconnect();b.q.disconnect();b.n=null}}}}
  // ---------- Musique : cinq couches qui tournent ensemble, dosees par le danger
  musique(){const L=['mus_nappe','mus_pouls','mus_percu','mus_cuivres','mus_final','mus_plaine'].filter(k=>this.t[k]||SONS[k]),lance=()=>{if(!this.pret)return setTimeout(lance,200);const t=this.c.currentTime+.12;for(const k of L){const b=this.t[k]?.[0];if(!b)continue;const n=this.c.createBufferSource(),g=this.c.createGain();n.buffer=b;n.loop=true;g.gain.value=0;n.connect(g);g.connect(this.bmus);n.start(t);this.mu[k]={n,g,v:0}}};lance()}
  jouerPonct(nom,g=1){if(!this.c||!this.t[nom])return;const n=this.c.createBufferSource(),v=this.c.createGain();n.buffer=choix(this.t[nom]);v.gain.value=SONS[nom].gain*g;n.connect(v);v.connect(this.bmus);n.start();(this.ponct=(this.ponct||[]).filter(p=>!p.fin)).push(n);n.volume=v;n.onended=()=>{n.fin=1};return n}
  couches(dt){
    const P=G_P,D=this.danger,vague=P.phase==='vague',fin=P.etat==='fin'||this.aube,c={mus_nappe:P.etat==='titre'||P.phase==='camp'?.8+.2*sin(U.temps.value*.05):vague?mix(.95,.35,rampe(D,.3,.8)):.85,mus_pouls:vague?rampe(D,.12,.42):0,mus_percu:vague?rampe(D,.36,.62):0,mus_cuivres:vague?rampe(D,.66,.95):0,mus_final:vague&&GEANTS[1]?.vif?.95:0,mus_plaine:vague?mix(.75,.35,rampe(D,.5,.9)):0};
    for(const [k,m] of Object.entries(this.mu)){const v=(this.mort||fin?0:c[k]||0);m.v+=(v-m.v)*vers(v>m.v?.9:.35,dt);m.g.gain.setTargetAtTime(m.v*SONS[k].gain,this.c.currentTime,.06)}
  }
  // ---------- Une image : le grouillement, la respiration, le vent
  maj(dt){
    if(!this.c||!this.pret)return;const E=G_ESSAIM,J=G_J,c=G_R.cam.position,e=G_R.cam.matrixWorld.elements;let lo=0,pr=0,mu=0,lx=0,px=0,m=1e9,qi=-1;const pas=max(1,floor(E.n/500));for(let i=(this.tk=(this.tk||0)+1)%pas;i<E.n;i+=pas){if(fEt[i]!==1&&fEt[i]!==2)continue;const x=fX[i]-c.x,z=fZ[i]-c.z,y=fY[i]-c.y,d=hypot(x,y,z),w=pas*(fEsp[i]===1?3:1),l=(x*e[0]+z*e[2])/max(d,1);if(d<60){const k=w/(1+d*d*.012);pr+=k;px+=k*l}const k2=w/(1+max(0,d-30)*.012);lo+=k2;lx+=k2*l;if(LISSE[icm(fX[i],fZ[i])])mu+=w/(1+d*.12);if(d<m){m=d;qi=i}}
    const jeu=P_ACTIF();this.lo=(this.lo||0)+((jeu?lo:0)-(this.lo||0))*vers(1.4,dt);this.pr=(this.pr||0)+((jeu?pr:0)-(this.pr||0))*vers(3,dt);const gl=min(1.5,sqrt(this.lo)*.052),gp=min(1.5,sqrt(this.pr)*.125);
    const ma=G_MAREE?.viv||0;if(jeu&&ma>30){const dx=G_MAREE.Mx-c.x,dz=G_MAREE.Mz-c.z,d=hypot(dx,dz)||1;this.boucle('armee_loin',min(1.1,sqrt(ma)*.022)/(1+d*.0006),1,lim((dx*e[0]+dz*e[2])/d*.6,-.6,.6))}if(gl>.01)this.boucle('nuee_loin',gl,.92+.10*min(1,this.lo/900),lim(lx/max(lo,1)*.7,-.6,.6));if(gp>.01)this.boucle('nuee_pres',gp,.96+.1*min(1,this.pr/40),lim(px/max(pr,1)*.7,-.6,.6));if(mu>1)this.boucle('grattement',min(1,mu*.03));
    if(jeu){this.pasT-=dt;if(this.pasT<0&&m<16&&qi>=0){this.pasT=lim(.11-this.pr*.002,.028,.12)*hasard(.7,1.4);const i=E.plusProche(c.x+autour0(8),c.y,c.z+autour0(8),12);if(i>=0)this.a('pas_fourmi',fX[i],fY[i],fZ[i],1)}this.strT-=dt;if(this.strT<0&&lo>3){this.strT=hasard(.5,3.4)/(1+lo*.004);const i=floor(random()*E.n);if(fEt[i]===1)this.a('stridulation',fX[i],fY[i]+1,fZ[i],1.1)}this.mandT-=dt;if(this.mandT<0&&m<14){this.mandT=hasard(.3,1.1);this.a('mandibules',fX[qi],fY[qi],fZ[qi],.6)}
      for(let k=0;k<2;k++){const i=floor(random()*E.n);if(fEsp[i]===1&&fEt[i]===1&&fAm[i]>.3&&random()<dt*6)this.a('soldate_pas',fX[i],fY[i],fZ[i],1)}}
    // Peur : le souffle change dans le casque, le coeur monte
    const pe=lim(this.pr*.022+(m<9?.35:0)+(J.saisi?1:0)+(5-J.vie)*.10+(J.vie<1.3?.4:0),0,1.3);this.peur=(this.peur||0)+(pe-(this.peur||0))*vers(pe>this.peur?2.4:.4,dt);if(jeu&&!J.mort){const p=this.peur;this.boucle('souffle_calme',.7*(1-rampe(p,.2,.5)));this.boucle('souffle_peur',rampe(p,.28,.7)*1.1,.92+.22*min(1,p));if(p>.55||J.vie<1.5)this.boucle('coeur',rampe(max(p,1.5-J.vie),.5,1.1)*.8,.85+.4*min(1,p));if(J.saisi)this.boucle('secoue',1.1);if(J.vie<1.05){this.al=(this.al||0)-dt;if(this.al<0){this.al=1.5;this.j('alerte',.8)}}}
    if(J.mort&&J.bourreau)this.boucle('secoue',.9);const C=G_CIEL.E;this.boucle(SONS.vent_desert?'vent_desert':'vent',.7*(1-.5*C.sab));if(C.sab>.05)this.boucle(SONS.tempete?'tempete':'vent_crete',1.15*C.sab);this.boucle('vent_crete',.18+.45*rampe(c.y,Y0+6,Y0+18));if(C.pluie>.05)this.boucle('pluie',1.1*C.pluie);const g=G_FORT.objets.find(o=>o.nom==='generateur');if(g){const d=hypot(g.x-c.x,g.z-c.z);if(d<40)this.boucle('generateur',.9/(1+d*.14))}
    if(this.flaq=E.flaques.length){let d=1e9;for(const f of E.flaques)d=min(d,hypot(f.x-c.x,f.z-c.z));if(d<40)this.boucle('acide_sol',1/(1+d*.15))}
    const dg=G_P.phase==='vague'?lim(.10+this.pr*.016+min(.35,this.lo*.00055)+(E.mur>0?.12:0)+(GEANTS[1]?.vif?.25:0),0,1):0;this.danger+=(dg-this.danger)*vers(dg>this.danger?.8:.12,dt);this.menace-=dt;if(this.menace<0&&this.danger>.5){this.menace=hasard(26,44);this.jouerPonct('mus_menace')}
    if(G_P.phase==='camp'||G_P.etat==='titre'||G_P.phase==='choix'){const d=hypot(c.x,c.z);if(SONS.camp_ambiance)this.boucle('camp_ambiance',(.55+.45*sin(U.temps.value*.11)*sin(U.temps.value*.037))*(1-rampe(d,30,80)))}if(SONS.oeuf_palpite)for(const n of PONTES)if(n.vif){const d=hypot(n.x-c.x,n.z-c.z);if(d<70)this.boucle('oeuf_palpite',(.35+.65*min(1,n.t/n.tE))/(1+d*.07),1+.35*min(1,n.t/n.tE))}
    this.couches(dt);this.tenirBoucles(dt);
  }
}
const P_ACTIF=()=>G_P&&(G_P.etat==='jeu'||G_P.etat==='mort');

// ===== 105-plan.js
// Batir, tout a la souris, sur la base vue de haut. Le meme outil au camp (dans les menus) et en mission (le combat attend).
// Un clic sur un ouvrage du bas le prend, un clic sur le sol le pose. Maintenir et tourner la souris l'oriente. Un ouvrage pose se choisit, se tire ailleurs, et porte ses fleches.
// ZQSD, le glisser et les boutons de droite ne font que bouger la vue. Debride, c'est l'editeur de la fin de jeu.
const TERRE={haut:{nom:'Relever',txt:'Une butte de quatre mètres de large.'},bas:{nom:'Creuser',txt:'Un fossé. Elles y descendent, elles y ralentissent.'},plat:{nom:'Aplanir',txt:'Rend le sol d’origine.'}},PAS_A=PI/12;
// Le relief modele par le joueur : une liste de coups de pelle, en coordonnees de base
function terrasser(L){for(const o of L||[]){const x=o.x,z=G_BASE.z(o.s),R=o.R||4.5;G_TERRAIN.modeler(x,z,R,(k,X,Z,y)=>{const d=((X-x)**2+(Z-z)**2)/(R*R);if(d>=1)return y;const f=(1-d)*(1-d)*(1+.12*gn(X*.7,Z*.7));if(o.t==='plat')return mix(y,H0[k],min(1,f*1.6));SOLD[k*4]=max(SOLD[k*4],(o.t==='bas'?210:120)*f);return lim(y+(o.t==='haut'?1.5:-1.5)*f,H0[k]-4.5,H0[k]+7)})}}
class Plan{
  constructor(){
    // k : l'outil pris. sel : l'ouvrage choisi. dep : l'ouvrage qu'on deplace. geste : ce que fait le bouton enfonce ('poser', 'tirer', 'glisser', 'tourner')
    this.x=0;this.z=0;this.ya=.55;this.ta=.86;this.d=62;this.k=null;this.sel=null;this.dep=null;this.a=PI;this.h=new V3();this.ok=false;this.pq='';this.pile=[];this.sx=0;this.sy=0;this.rien=1;this.lib=0;this.geste=null;this.cb={};this.poses=[];this.frais=new Set();
    const v=$('vue');v.addEventListener('pointermove',e=>{this.sx=e.clientX;this.sy=e.clientY;this.rien=0;if(this.actif)this.glisser(e)});v.addEventListener('pointerleave',()=>{if(!this.geste)this.rien=1});
    v.addEventListener('pointerdown',e=>{if(!this.actif)return;this.sx=e.clientX;this.sy=e.clientY;this.rien=0;e.preventDefault();try{v.setPointerCapture(e.pointerId)}catch(q){}this.enfoncer(e.button)});
    v.addEventListener('pointerup',e=>{if(!this.actif){this.geste=null;return}this.sx=e.clientX;this.sy=e.clientY;this.relacher()});v.addEventListener('pointercancel',()=>{this.geste=null});
    v.addEventListener('wheel',e=>{if(this.actif)this.d=lim(this.d*(1+sign(e.deltaY)*.12),16,150)},{passive:true});
    // Le clavier n'est jamais necessaire : Echap et R doublent des boutons
    addEventListener('keydown',e=>{if(!this.actif||/^(INPUT|TEXTAREA)$/.test(e.target.tagName)||G_HUD.sur)return;if(this.geste){if(e.code==='Escape')e.stopImmediatePropagation();return}if(e.code==='Escape'){e.stopImmediatePropagation();if(!this.renoncer())G_P.revenir()}else if(e.code==='KeyT'){e.stopImmediatePropagation();G_P.revenir()}else if(e.code==='KeyR')this.tourner(e.shiftKey?-PAS_A*2:PAS_A*2);else if(e.code==='Delete'&&this.sel)this.vendre();else if((e.ctrlKey||e.metaKey)&&(e.key==='z'||e.key==='Z')){e.preventDefault();this.annuler()}});
    this.fils=[];const n=48;for(let i=0;i<n;i++){const f=new T.LineSegments(this.cube(1,1,1),new T.LineBasicMaterial({color:0xffffff,transparent:true,opacity:.95,depthTest:false}));f.visible=false;f.renderOrder=21;f.frustumCulled=false;G_R.fx.add(f);this.fils.push(f)}
    const ajout=(g,co,op=.8,L)=>{const m=new (L?T.LineSegments:T.Mesh)(g,new (L?T.LineBasicMaterial:T.MeshBasicMaterial)({color:co,transparent:true,opacity:op,depthTest:false,side:T.DoubleSide}));m.visible=false;m.renderOrder=20;m.frustumCulled=false;G_R.fx.add(m);return m},g=new T.RingGeometry(.995,1,128);g.rotateX(-PI/2);this.anneau=ajout(g,0xffffff,.7);
    // L'avant de l'ouvrage : une pointe au sol
    {const f=new T.BufferGeometry();f.setAttribute('position',new T.Float32BufferAttribute([-.9,0,0,.9,0,0,0,0,1.5],3));this.fleche=ajout(f,0xffffff,.95)}
    // Les limites : jusqu'ou l'on batit, et ce qui reste libre autour de la foreuse. Elles epousent le terrain
    const cercle=co=>{const b=new T.BufferGeometry();b.setAttribute('position',new T.BufferAttribute(new Float32Array(120*18),3));return ajout(b,co,.62)};this.bord=cercle(0xebe4d6);this.coeur=cercle(0xff6a48);
  }
  cube(x,y,z){const b=new T.BoxGeometry(x,y,z);b.translate(0,y/2,0);return new T.EdgesGeometry(b)}
  get mission(){return G_P?.etat==='plan'}
  get actif(){return (G_P?.etat==='titre'||this.mission)&&!G_P.part&&G_HUD?.vue==='base'&&G_HUD.o==='batir'&&!this.anim}
  // En mission, on ne touche qu'a ce qu'on vient de poser : ce qui se bat deja reste en place
  get L(){return this.mission?this.poses:G_P.camp.base}
  get mat(){return this.mission?G_P.mat:G_P.camp.mat}
  taille(k){return TAILLES[k]||[1.6,1.9,1.6]}
  portee(k){const D=DEFENSES[k];return D?.port||(D?.allie?ALLIES[k].port:0)}
  ouvrir(x=3.6,z=6,d=72){this.frais.clear();this.poses=[];this.rien=1;this.geste=null;this.k=this.sel=this.dep=null;this.x=lim(x,-60,60);this.z=lim(z,-60,60);this.d=d;this.lib=max(this.lib,.35)}
  // ---------- Camera
  camera(dr){
    const c=G_R.cam,b=this.actif;if(b){const q=dr*this.d*.9,k=(...L)=>L.some(x=>touches.has(x))?1:0,a=k('KeyW','ArrowUp')-k('KeyS','ArrowDown'),l=k('KeyD','ArrowRight')-k('KeyA','ArrowLeft'),s=sin(this.ya),o=cos(this.ya);this.x=lim(this.x+(l*o-a*s)*q,-120,120);this.z=lim(this.z+(-l*s-a*o)*q,-120,120);if(this.cb.ya)this.ya=angle(this.ya+this.cb.ya*dr*1.5);if(this.cb.d)this.d=lim(this.d*(1+this.cb.d*dr*1.3),16,150);this.lib=min(1,this.lib+dr*2.2)}else{this.cb={};this.lib=max(0,this.lib-dr*1.6)}
    // Hors du plan, la vue tourne lentement autour de la cour
    const V=G_HUD?.vue,ti=this.ti=lim((this.ti??1)+(V==='titre'?1:-1)*dr*.7,0,1),ar=G_HUD?.o==='armes',so=this.so=lim((this.so||0)+(V==='base'&&(ar||G_HUD.o==='soldat')?1:-1)*dr*1.5,0,1),sl=this.sl=(this.sl??-.95)+((ar?-.52:-.95)-(this.sl??-.95))*vers(5,dr);
    if(so>.001&&!b){const k=doux(so),h=G_J.p,l=G_J.lacet+.52+.10*sin((this.t||0)*.3),A=T1.set(h.x+sin(l)*3.9*G_J.ech,h.y+1.75,h.z+cos(l)*3.9*G_J.ech),B=T2.set(h.x+cos(l)*sl,h.y+1.18*G_J.ech,h.z-sin(l)*sl);this.fin=[k,A.clone(),B.clone()]}else this.fin=null;
    const t=(this.t=(this.t||0)+dr)*.035,u=doux(this.lib),w=doux(ti),R=mix(mix(40,24,w),this.d,u),ya=mix(mix(.62+.34*sin(t),.45+.12*sin(t),w),this.ya,u),ta=mix(mix(.30,.055,w),this.ta,u),X=mix(mix(0,3.5,w),this.x,u),Z=mix(mix(2,-1,w),this.z,u),y0=sol(X,Z);c.position.set(X+sin(ya)*cos(ta)*R,y0+sin(ta)*R+1,Z+cos(ya)*cos(ta)*R);const g=sol(c.position.x,c.position.z)+2.5;if(c.position.y<g)c.position.y=g;c.up.set(0,1,0);T3.set(X,y0+mix(mix(3,5.6,w),0,u),Z);if(this.fin){const [k,A,B]=this.fin;c.position.lerp(A,k);T3.lerp(B,k)}c.lookAt(T3);if(c.fov!==46){c.fov=46;c.updateProjectionMatrix()}c.updateMatrixWorld();G_J.camPos.copy(c.position);
    this.montrer(b);
  }
  recentrer(){this.x=3.6;this.z=6;this.d=72;this.ya=.55;this.ta=.86}
  // ---------- La main : un geste commence quand le bouton s'enfonce, et finit quand il se releve
  enfoncer(b){
    this.gx=this.sx;this.gy=this.sy;this.lx=this.sx;this.ly=this.sy;this.lo=0;if(b!==0){this.geste='tourner';return}
    if(this.k||this.dep){const p=this.viser();if(!p){this.geste='glisser';return}this.montrer(true);this.geste='poser';this.ancre={x:p.x,z:p.z,y:p.y,h:p.h||0,a:p.a};return}
    const o=this.toucher();this.geste=o?'tirer':'glisser';this.pris=o;const q=o&&this.sousSouris();this.main=q&&hypot(q.x-o.x,q.z-G_BASE.z(o.s))<14?{x:q.x,z:q.z}:null}
  glisser(e){
    if(!this.geste)return;const dx=this.sx-this.lx,dy=this.sy-this.ly;this.lx=this.sx;this.ly=this.sy;this.lo=max(this.lo,hypot(this.sx-this.gx,this.sy-this.gy));
    if(this.geste==='tourner'){if(this.lo>5){this.ya=angle(this.ya-dx*.005);this.ta=lim(this.ta+dy*.004,.22,1.45)}}
    else if(this.geste==='glisser'){if(this.lo>5){const q=this.d*.0013,c=cos(this.ya),s=sin(this.ya);this.x=lim(this.x-(dx*c+dy*s)*q,-120,120);this.z=lim(this.z-(-dx*s+dy*c)*q,-120,120)}}
    // L'ouvrage reste ou l'on a appuye, et son avant suit la souris
    else if(this.geste==='poser'){if(this.lo>22&&!TERRE[this.k]){const p=this.sousSouris();if(p){const d=hypot(p.x-this.ancre.x,p.z-this.ancre.z);if(d>1){this.a=round(atan2(p.x-this.ancre.x,p.z-this.ancre.z)/(PAS_A/2))*(PAS_A/2);this.ancre.a=this.a;this.oriente=1}}}}
    else if(this.geste==='tirer'&&this.lo>7&&!this.dep){if(this.pris.m){G_SON.j('ui_refus');this.geste='glisser';return}const o=this.pris,p=this.main;this.prise=p?[o.x-p.x,G_BASE.z(o.s)-p.z]:null;this.sel=o;this.deplacer();this.tire=1}}
  relacher(){
    const g=this.geste,court=this.lo<=7;this.geste=null;
    if(g==='tourner'){if(court)this.renoncer()}
    else if(g==='poser'){this.geste='poser';this.poser();this.geste=null;this.ancre=null}
    else if(g==='tirer'){if(this.dep){this.montrer(true);if(this.ok){this.poser();this.tire=0}else{const q=this.pq;this.lacher();G_HUD.pourquoi(q);G_SON.j('ui_refus')}}else this.choisir(this.L.includes(this.pris)?this.pris:null)}
    else if(g==='glisser'&&court)this.choisir(null)}
  // Clic droit ou Echap : on repose l'outil, puis on lache l'ouvrage choisi. Rien a lacher : faux
  renoncer(){if(this.dep){this.lacher();return true}if(this.k||this.sel){this.k=null;this.sel=null;G_SON.j('ui_survol');G_HUD.batir();return true}return false}
  prendre(k){if(this.dep)this.lacher();this.k=this.k===k?null:k;this.sel=null;G_HUD.batir()}
  choisir(o){if(this.sel!==o)G_SON.j(o?'ui_clic':'ui_survol');this.sel=o;if(o)this.a=o.a;G_HUD.batir()}
  rayon_(){const c=G_R.cam;return [c.position.clone(),new V3(this.sx/innerWidth*2-1,1-this.sy/innerHeight*2,.5).unproject(c).sub(c.position).normalize()]}
  sousSouris(){const [o,d]=this.rayon_(),a=rayonSol(o,d,500);return a>=500?null:o.addScaledVector(d,a)}
  // L'ouvrage sous la souris : ce que le rayon touche d'abord, puis l'emprise au sol la plus petite
  toucher(){
    const [o,d]=this.rayon_(),L=this.L,a=rayonSol(o,d,500);let m=null,b=1e9;const t=G_FORT.rayon(o,d,min(a+1,499)),q=t<a+1&&G_FORT.vise?.[0]?.lot?.ref;if(q&&L.includes(q))return q;
    // Sa boite, un peu elargie : on vise aussi bien une tour a travers son treillis qu'une petite mine
    for(const p of L){if(DEFENSES[p.k].terre)continue;const z=G_BASE.z(p.s),[X,Y,Z]=this.taille(p.k),c=cos(p.a),n=sin(p.a),u=o.x-p.x,w=o.z-z,O=[u*c-w*n,o.y-sol(p.x,z)-(p.h||0),u*n+w*c],V=[d.x*c-d.z*n,d.y,d.x*n+d.z*c],B=[[-X/2-.4,X/2+.4],[-.3,max(Y,1.2)+.3],[-Z/2-.4,Z/2+.4]];let t0=0,t1=a+2;for(let q=0;q<3;q++){const v=abs(V[q])<1e-6?1e-6:V[q],e=(B[q][0]-O[q])/v,g=(B[q][1]-O[q])/v;t0=max(t0,min(e,g));t1=min(t1,max(e,g))}if(t0<t1&&t0<b){b=t0;m=p}}if(m||a>=500)return m;
    const s=o.addScaledVector(d,a);b=1e9;for(const p of L){const [X,,Z]=this.taille(p.k),c=cos(p.a),n=sin(p.a),x=s.x-p.x,z=s.z-G_BASE.z(p.s),u=abs(x*c-z*n),v=abs(x*n+z*c);if(u<X/2+.6&&v<Z/2+.6&&X*Z<b){b=X*Z;m=p}}return m}
  // La place visee par l'outil : la grille au demi-metre, et un petit coup d'aimant quand la place est prise a un pas pres
  viser(){
    const k=this.k||this.dep?.k,D=DEFENSES[k];let p;if(this.geste==='poser'&&this.ancre){const A=this.ancre;p=this.h.set(A.x,A.y,A.z);p.a=A.a??this.a;p.h=A.h;return p}
    const s=this.sousSouris();if(!s)return null;p=this.h.copy(s);if(this.tire&&this.prise){p.x+=this.prise[0];p.z+=this.prise[1]}p.h=0;p.a=this.a;if(!k||TERRE[k])return p;
    if(D.bat){const r=G_BASE.accroche(k,p,this.a,this.L);if(r.lie){p.x=r.x;p.z=r.z;p.a=r.a;p.h=r.h;p.y=sol(p.x,p.z);return p}}
    p.x=round(p.x*2)/2;p.z=round(p.z*2)/2;if(!G_P.atelier)G_TOURS.proche(p,k,D.terre?5:2.5);const h=D.bat||D.terre||D.allie?sol(p.x,p.z):praticable(p.x,p.z);p.y=h;return p}
  // Ce qui empeche de poser, en clair
  refus(p,k){const q=G_TOURS.raison(p,k,G_P.atelier);if(q)return q;if(this.dep)return '';const o=this.offre(k);return o.etat==='libre'?'':o.etat==='cher'?'Il manque '+nb(ceil(o.prix-this.mat))+' matériaux':o.etat==='ferme'?'Pas encore disponible':'Tu en as posé le maximum'}
  tracer(l,R,vu){l.visible=vu;if(!vu)return;const s=R+'|'+(this.vt||0);if(l.s===s)return;l.s=s;const A=l.geometry.attributes.position,n=120,P=(i,a,e)=>{const x=sin(a)*(R+e),z=cos(a)*(R+e);A.setXYZ(i,x,sol(x,z)+.3,z)};for(let i=0;i<n;i++){const a=i/n*TAU,b=(i+.6)/n*TAU,e=.16;P(i*6,a,-e);P(i*6+1,a,e);P(i*6+2,b,e);P(i*6+3,a,-e);P(i*6+4,b,e);P(i*6+5,b,-e)}A.needsUpdate=true}
  montrer(b){this.vis=1;
    let n=0;const f=(k,x,y,z,a,co,op=.95)=>{if(n>=this.fils.length)return;const q=this.fils[n++],[X,Y,Z]=this.taille(k);q.visible=true;q.position.set(x,y+.05,z);q.scale.set(X,Y,Z);q.rotation.y=a;q.material.color.setHex(co);q.material.opacity=op};G_TOURS?.spectre?.cacher();this.anneau.visible=this.fleche.visible=false;const an=(p,R,co)=>{this.anneau.visible=true;this.anneau.position.set(p.x,sol(p.x,p.z)+.25,p.z);this.anneau.scale.setScalar(R);this.anneau.material.color.setHex(co)},fl=(k,x,z,a,co)=>{const [,,Z]=this.taille(k),r=Z/2+.8,X=x+sin(a)*r,W=z+cos(a)*r;this.fleche.visible=true;this.fleche.position.set(X,sol(X,W)+.25,W);this.fleche.rotation.y=a;this.fleche.material.color.setHex(co)};let bul=null,anc=null;
    const k=this.k||this.dep?.k;this.tracer(this.bord,G_BASE.C.rayon,b&&!G_P.atelier);this.tracer(this.coeur,k==='butte'?17:k==='fosse'?12:7,b&&!!k&&!TERRE[k]);
    if(b){for(const o of this.L)if(o.m)f(o.k,o.x,sol(o.x,G_BASE.z(o.s))+(o.h||0),G_BASE.z(o.s),o.a,0xff5a34,.5+.3*sin(this.t*4));const p=k&&!this.rien?this.viser():null;
      if(p){if(TERRE[k]){this.ok=G_BASE.permis(p.x,p.z,true);an(p,4.5,0xffffff)}else{this.pq=this.refus(p,k);this.ok=!this.pq;const co=this.ok?0xffffff:0xff4a30;(G_TOURS.spectre??=new Spectre()).montrer(k,p,p.a??this.a,this.ok);fl(k,p.x,p.z,p.a??this.a,co);const R=this.portee(k);if(R)an(p,R,co);bul=this.ok?'':this.pq;anc=this.geste==='poser'?p:null}}
      else if(k){this.ok=false}
      else{const o=this.sel;if(o){const z=G_BASE.z(o.s);f(o.k,o.x,sol(o.x,z)+(o.h||0),z,o.a,0xffd9a0);if(!o.m)fl(o.k,o.x,z,o.a,0xffd9a0);const R=this.portee(o.k);if(R)an({x:o.x,z},R,0xffd9a0)}
        // Ce qui repond a un clic s'eclaire sous la souris
        const s=!this.rien&&!this.geste?this.toucher():null;this.survol=s;if(s&&s!==o){const z=G_BASE.z(s.s);f(s.k,s.x,sol(s.x,z)+(s.h||0),z,s.a,0xebe4d6,.55)}}}
    for(let i=n;i<this.fils.length;i++)this.fils[i].visible=false;const cu=!b?'':this.geste==='glisser'||this.geste==='tourner'||this.dep?'grabbing':k?'crosshair':this.survol?'pointer':'grab';if(this.cu!==cu)$('vue').style.cursor=this.cu=cu;G_HUD?.anse?.(b?this.ou():null,b?bul:null)}
  // Ou accrocher les fleches de l'ouvrage choisi, a l'ecran
  ou(){const o=this.sel;if(!o||this.dep)return null;const z=G_BASE.z(o.s),v=T5.set(o.x,sol(o.x,z)+(o.h||0),z).project(G_R.cam);return [(v.x*.5+.5)*innerWidth,(-v.y*.5+.5)*innerHeight]}
  cacher(){if(!this.vis)return;this.vis=0;if(this.cu)$('vue').style.cursor=this.cu='';G_TOURS?.spectre?.cacher();for(const f of this.fils)f.visible=false;for(const m of [this.anneau,this.fleche,this.bord,this.coeur])m.visible=false;G_HUD?.anse?.(null,null)}
  offre(k){return this.mission?G_P.offre(k):G_P.offre(k,this.L,G_P.camp.mat)}
  // La surface suit tout de suite, meme quand le temps est arrete
  poseNette(){G_FORT.tRas=0;G_FORT.maj(0);this.vt=(this.vt||0)+1}
  // ---------- Gestes
  // Une copie ne vaut que pour la base ou elle a ete prise
  garder(){if(this.mission)return;const c=G_P.camp;this.pile.push([c,JSON.stringify([this.L,c.mat,c.sol||[],c.etat,this.L.map((o,i)=>this.frais.has(o)?i:-1).filter(i=>i>=0)])]);if(this.pile.length>60)this.pile.shift()}
  restaurer(c,t_){const [b,p,t,e,F]=JSON.parse(t_);c.base=b;c.mat=p;if(c.sol){c.sol=t;c.etat=e}this.frais=new Set((F||[]).map(i=>b[i]))}
  annuler(){if(this.geste)return;if(this.dep){this.lacher();return}if(this.mission){const q=this.poses[this.poses.length-1];if(!q){G_SON.j('ui_refus');return}this.sel=q;this.vendre();return}
    const c=G_P.camp,s=this.pile.pop();if(!s||s[0]!==c){this.pile.length=0;G_SON.j('ui_refus');G_HUD.batir();return}this.restaurer(c,s[1]);this.k=null;this.sel=null;this.dep=null;G_P.sauver();this.refaire();G_SON.j('ui_clic');G_HUD.batir()}
  // Remet la base entiere a partir de sa liste. Le chasseur reste ou il etait
  refaire(){const J=G_J,p=[J.p.x,J.p.z,J.lacet];G_P.rebatir();J.p.set(p[0],sol(p[0],p[1]),p[1]);J.lacet=p[2];if(G_P.etat==='titre'&&G_HUD.o==='batir')G_P.heure(.9,true);this.poseNette()}
  poser(){
    // La souris a pu bouger depuis la derniere image : la place est revue avant de poser
    this.montrer(true);const p=this.viser();if(!p)return;const c=G_P.camp,k=this.k||this.dep?.k;if(!k)return;
    if(TERRE[k]){if(!this.ok)return;this.garder();c.sol??=[];if(c.sol.length>=240){this.pile.pop();G_SON.j('ui_refus');return}const o={t:k,x:+p.x.toFixed(1),s:+G_BASE.s(p.z).toFixed(1),R:4.5};c.sol.push(o);terrasser([o]);G_FORT.sale(p.x,p.z,6);this.poseNette();G_SON.j('ui_pose');G_P.sauver();return}
    if(!this.ok){G_SON.j('ui_refus');G_HUD.pourquoi(this.pq);return}
    const D=DEFENSES[k],h=D.bat?p.h||0:p.y-sol(p.x,p.z),q={k,x:+p.x.toFixed(2),s:+G_BASE.s(p.z).toFixed(2),a:+angle(p.a??this.a).toFixed(3)};if(h>.4&&!D.allie)q.h=+h.toFixed(2);
    if(this.mission){const pr=this.dep?0:this.offre(k).prix;G_P.mat-=pr;this.poses.push(q);G_BASE.neufs.push(q)}
    else{if(!this.dep)this.garder();if(this.dep){if(this.dep.g)q.g=this.dep.g;if(this.frais.delete(this.dep))this.frais.add(q)}else{c.mat-=this.offre(k).prix;this.frais.add(q)}this.L.push(q);/* La place manque : une epave s'en va */while(this.L.length>OUV_MAX){const e=this.L.find(o=>o.m);if(!e)break;G_BASE.oter(e);this.L.splice(this.L.indexOf(e),1)}}
    this.dep=null;this.chu=0;if(q.h&&D.bat&&!this.mission)this.refaire();else{G_BASE.placer(q);this.poseNette()}
    G_SON.j(D.terre&&SONS.pose_terre?'pose_terre':SONS.ui_pose?'ui_pose':'tour_pose',.9);G_FX.poussiere(p.x,p.y,p.z,3,10);if(!this.mission)G_P.sauver();
    // L'ouvrage pose reste choisi, avec ses fleches autour
    this.k=null;this.sel=q;this.a=q.a;G_HUD.batir()}
  // Encore un, du meme genre et dans le meme sens
  doubler(){const o=this.sel;if(!o||this.geste)return;const f=this.offre(o.k);if(f.etat!=='libre'){G_SON.j('ui_refus');G_HUD.refusB(o.k,f);return}this.k=o.k;this.a=o.a;this.sel=null;G_SON.j('ui_clic');G_HUD.batir()}
  tourner(a){const o=this.sel;if(o&&!this.k&&!this.dep){if(o.m){G_SON.j('ui_refus');return}const av=o.a,t=U.temps.value;if(this.tO!==o){this.garder();this.tO=o}o.a=this.a=+angle(o.a+a).toFixed(3);G_BASE.oter(o);this.poseNette();if(DEFENSES[o.k].terre||DEFENSES[o.k].bat){const q=G_TOURS.raison({x:o.x,z:G_BASE.z(o.s),y:sol(o.x,G_BASE.z(o.s)),a:o.a,h:o.h||0},o.k,G_P.atelier);if(q){o.a=this.a=av;G_HUD.pourquoi(q);G_SON.j('ui_refus');G_BASE.placer(o);this.poseNette();return}}G_BASE.placer(o);this.poseNette();if(!this.mission)G_P.sauver()}else this.a=angle(this.a+a);G_SON.j(SONS.ui_tourne?'ui_tourne':'ui_survol',.7)}
  vendre(){const o=this.sel;if(!o||this.geste||!this.L.includes(o))return;if(this.mission){G_BASE.oter(o);this.poses.splice(this.poses.indexOf(o),1);const i=G_BASE.neufs.indexOf(o);if(i>=0)G_BASE.neufs.splice(i,1);if(!G_P.atelier)G_P.mat+=DEFENSES[o.k].prix;this.sel=null;this.poseNette();G_SON.j(SONS.ui_vend?'ui_vend':'ui_achat');G_HUD.batir();return}
    this.garder();const plein=this.frais.delete(o)&&!G_P.atelier?DEFENSES[o.k].prix-G_P.valeur(o):0;G_BASE.oter(o);G_P.vendre(o);G_P.camp.mat+=plein;if(this.tomber())G_P.sauver();else if(DEFENSES[o.k].terre&&G_P.camp.sol?.length)this.refaire();else this.poseNette();if(plein)G_P.sauver();this.sel=null;G_SON.j(SONS.ui_vend?'ui_vend':'ui_achat');G_HUD.batir()}
  // Pose par erreur a l'instant : on rend tout. Sinon, sept dixiemes
  rend(o){return this.mission||this.frais.has(o)?DEFENSES[o.k].prix:G_P.valeur(o)}
  // Retirer un plancher : ce qu'il portait se pose au sol, sans rien perdre
  tomber(){let n=0;for(let q=0;q<4;q++){const L=G_BASE.orphelins(this.L);if(!L.length)break;for(const o of L){o.h=max(0,o.h-2.4);if(o.h<.4)delete o.h;n++}}if(n)this.refaire();return n}
  deplacer(){const o=this.sel,n=this.L.indexOf(o);if(!o||o.m||n<0)return;this.garder();G_BASE.oter(o);this.L.splice(n,1);this.rang=n;if(this.mission){const i=this.rangN=G_BASE.neufs.indexOf(o);if(i>=0)G_BASE.neufs.splice(i,1)}else{this.chu=this.tomber();if(!this.chu&&DEFENSES[o.k].terre&&G_P.camp.sol?.length)this.refaire()}this.poseNette();this.dep=o;this.sel=null;this.a=o.a;G_HUD.batir()}
  // Renoncer au deplacement remet aussi en place ce qui etait descendu
  lacher(){const o=this.dep;this.dep=null;this.tire=0;if(!o)return;if(this.chu){const s=this.pile.pop(),c=G_P.camp;this.chu=0;if(s&&s[0]===c){this.restaurer(c,s[1]);this.sel=null;this.refaire()}}else{this.L.splice(this.rang??this.L.length,0,o);if(this.mission)G_BASE.neufs.splice(this.rangN<0?G_BASE.neufs.length:this.rangN,0,o);else this.pile.pop();G_BASE.placer(o);this.poseNette();this.sel=o}G_HUD.batir()}
  relever(L){let n=0;this.garder();for(const o of L)if(G_P.relever(o)){G_BASE.placer(o);n++}if(!n)this.pile.pop();this.poseNette();G_SON.j(n?SONS.ui_pose?'ui_pose':'ui_achat':'ui_refus');G_HUD.batir();return n}
  quitter(){if(this.dep)this.lacher();this.k=null;this.sel=null;this.geste=null;this.tO=null}
}
let G_PLAN=null;

// ===== 106-drapeau.js
// Le drapeau du camp : la couleur et l'embleme du joueur, dans le vrai vent
let G_DRAPEAU=null;
class Drapeau{
  constructor(scene){const c=this.c=document.createElement('canvas');c.width=512;c.height=320;this.t=new T.CanvasTexture(c);this.t.colorSpace=T.NoColorSpace;this.t.anisotropy=8;this.p={value:new T.Vector4(0,-999,0,1)};const g=new T.PlaneGeometry(1,1,20,8);g.translate(.5,0,0);
    const r=matiere({nom:'drapeau',double:true,ombre:false,u:{tDra:{value:this.t},oDra:this.p},vs:'out vec2 vU;uniform vec4 oDra;',vp:`{vec3 p=position*vec3(2.5,1.55,1.);vU=uv;float k=uv.x,f=length(vent)*.6+.55,w=temps*(4.6+2.*f);vec2 v=normalize(vent+vec2(.001));float z=(sin(k*7.-w)*.30+sin(k*12.5-w*1.7+uv.y*2.)*.12)*k*f,dz=(cos(k*7.-w)*2.1+cos(k*12.5-w*1.7+uv.y*2.)*1.5)*f/2.5;p.y-=k*k*.42/f*.5;p.x*=.97-.04*f;gP=oDra.xyz+vec3(v.x*p.x-v.y*z,p.y,v.y*p.x+v.x*z);gN=normalize(vec3(-v.y,0.,v.x)-vec3(v.x,0.,v.y)*dz);}`,fs:'in vec2 vU;uniform sampler2D tDra;',fm:'alb=texture(tDra,vU).rgb;alb*=.8+.3*texture(tBruit,vU*3.).r;rug=.92;trans=.55;F0=.02;'});
    this.m=new T.Mesh(g,r.m);this.m.frustumCulled=false;scene.add(this.m);const h=new T.CylinderGeometry(.032,.05,5.6,8);h.translate(0,-1.95,0);const s=matiere({nom:'hampe',ombre:false,u:{oDra:this.p},vs:'uniform vec4 oDra;',vp:'gP=position+oDra.xyz;gN=normal;',fm:'alb=vec3(.10,.095,.085);rug=.5;met=.6;'});this.h=new T.Mesh(h,s.m);this.h.frustumCulled=false;scene.add(this.h)}
  // La texture est en lumiere lineaire, comme les autres
  peindre(c,d){const q=this.c.getContext('2d'),li=h=>{const k=new T.Color(h),f=v=>round(255*lim(v*.9,0,1));return `rgb(${f(k.r)},${f(k.g)},${f(k.b)})`};q.setTransform(1,0,0,1,0,0);q.fillStyle=li(c[1]);q.fillRect(0,0,512,320);q.fillStyle=li('#1d140d');q.fillRect(0,0,34,320);q.save();q.translate(158,42);q.scale(7.4,7.4);q.fill(new Path2D(d));q.restore();const r=new Alea(77);q.globalAlpha=.5;for(let i=0;i<70;i++){const x=512-r.n()**2*120,y=r.n()*320;q.fillRect(x,y,r.e(2,12),r.e(1,5))}q.globalAlpha=1;this.t.needsUpdate=true}
  maj(){const [x,z]=G_BASE.mat,y=sol(x,z)+4.6;if((G_P?.coeur??1)>SEUIL*.9)this.p.value.set(x,y,z,1);else this.p.value.y+=(y-9-this.p.value.y)*.02}
}

// ===== 110-interface.js
// L'affichage. En mission : un cap en haut, le camp vu de haut a gauche, le registre des prises a droite. Entre deux missions : le vrai camp, et un carnet pose dessus.
const QUI={cal:'Calibre, armurier',equ:'Équerre, chantier',com:'Le Comptoir'},quiDit=id=>QUI[/^(cal|equ|com)_/.exec(id)?.[1]]||'Mado',
CLAV={KeyW:'Z',KeyA:'Q',KeyS:'S',KeyD:'D',KeyQ:'A'};navigator.keyboard?.getLayoutMap?.().then(m=>{for(const k of ['KeyW','KeyA','KeyS','KeyD','KeyE','KeyR','KeyF','KeyG','KeyX','KeyT','KeyB','KeyQ','KeyC'])CLAV[k]=(m.get(k)||k[3]).toUpperCase()}).catch(()=>{});
const tch=k=>CLAV[k]||k.replace('Key',''),deplac=()=>tch('KeyW')+tch('KeyA')+tch('KeyS')+tch('KeyD'),virg=(v,n=1)=>v.toFixed(n).replace('.',',');
// Le chasseur : huit peintures d'armure, huit marques. La premiere est la peinture d'origine
const COULS=[['Rouille','#d8733c','#160c05'],['Brique','#c9503f','#180503'],['Ocre','#d3a43c','#181104'],['Olive','#8f9e54','#0d1204'],['Pétrole','#5c9aa3','#041214'],['Ardoise','#7d97b8','#060d16'],['Prune','#a07ba6','#120914'],['Os','#e2d9c8','#15110c']],
EMBS=[['La borne','M13 2h6v28h-6zM4 9h7v3H4zm17 6h7v3h-7z'],['Mandibules','M12 3C3 9 2 21 12 30c-2-5-1-9 3-11-4-4-5-9-3-16Zm8 0c9 6 10 18 0 27 2-5 1-9-3-11 4-4 5-9 3-16Z'],['Le derrick','M15 1h2l7 29h-4l-1.500-7h-5L12 30H8L15 1Zm1 9-1.700 7h3.400L16 10Z'],['La foudre','M19 1 5 18h8l-3 13L26 13h-8l2-12Z'],['La flamme','M17 1c1 7 9 10 9 19a10 10 0 0 1-20 0c0-4 2-7 4-10 1 3 2 5 4 5 1-5 0-9 3-14Z'],['L’étoile','m16 1 4 11 11 .5-9 7 3 11-9-6.500-9 6.500 3-11-9-7L12 12l4-11Z'],['La goutte','M16 1c5 9 9 13 9 19a9 9 0 0 1-18 0c0-6 4-10 9-19Z'],['Le neuf','M16 2a8.500 8.500 0 0 1 8.500 8.500c0 3.500-1.500 6-3 8.500L15 30h-5.500l5.600-11A8.500 8.500 0 1 1 16 2Zm0 4.500a4 4 0 1 0 0 8 4 4 0 0 0 0-8Z']],
ICO={bond:'M4 13 12 5l8 8-1.800 1.800L12 8.600l-6.200 6.200L4 13Zm0 7 8-8 8 8-1.800 1.800L12 15.600l-6.200 6.200L4 20Z',onde:'M12 10a2 2 0 1 1 0 4 2 2 0 0 1 0-4ZM12 2.500a9.500 9.500 0 0 1 6.700 2.800l-1.400 1.400a7.500 7.500 0 0 0-10.600 0L5.300 5.300A9.500 9.500 0 0 1 12 2.500Zm0 19a9.500 9.500 0 0 1-6.700-2.800l1.400-1.400a7.500 7.500 0 0 0 10.600 0l1.400 1.400a9.500 9.500 0 0 1-6.700 2.800Z',grenade:'M9.500 2h5v2.500h2.800l2.400 3.300-1.300 1L16.300 6h-1.800v1.900a6.900 6.900 0 1 1-5 0V2Z',foudre:'M14 1 4.500 14H11l-2 9L19.500 9.500H13L14 1Z',baudet:'M5 4h14v10h-3v3h2v4h-4v-7h-4v7H6v-4h2v-3H5V4Zm7 2.300a2.700 2.700 0 1 0 0 5.400 2.700 2.700 0 0 0 0-5.400Z',vol:'M12 3 21 11 19.300 12.700 13.200 7.300V21h-2.400V7.300L4.700 12.700 3 11 12 3Z',elan:'M12 4 20 12l-8 8-1.800-1.800L15.300 13H4v-2h11.300l-5.100-5.200L12 4Z',marcheur:'M6 3h12v7h-2l1 4-2 2v5h-4v-6h2v-2h-2v2l-1 6H6v-5l2-2 1-4H6V3Zm3 2.500v2h6v-2H9Z'},
// Le portrait d'un appel est celui de ce qu'il fait venir
VIGM={appui:'avion',bombardier:'avion',poste:'tour_mitrailleuse',soin:'lampe_camp',marcheur:'robot',guide:'roquette_mun'},
embUrl=i=>`url("data:image/svg+xml,${encodeURIComponent(`<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 32 32'><path fill-rule='evenodd' d='${EMBS[i][1]}'/></svg>`)}")`,
// Ce qu'une mission envoie, a peu pres : la somme de ses manoeuvres, et les caps d'ou ca vient
effectifB=(B,d)=>{const I={fente:4,terrier:4,maree:3,phalange:4,tenaille:2,acides:3,sape:4,colonne:2,percee:2};let n=0;for(const s of B.sc)if(I[s[1]])n+=+s[I[s[1]]]||0;else if(s[1]==='site')n+=s[4].n;n*=DIF[d].m*(B===G_P.B?G_P.affaibli:1);if(n<40)return round(n);const p=n<100?5:n<1000?50:100;return round(n/p)*p},
capsB=B=>{const S=new Set();for(const s of B.sc){if(s[1]==='site'&&s[0]<=0)S.add(round(s[2]/45)%8);else if(s[1]==='colonne')S.add(6);else if(s[1]==='terrier')S.add(round(((s[2]%360)+360)%360/45)%8);else if(['maree','colosses','phalange','acides'].includes(s[1])&&VOIES[s[2]])S.add(round(VOIES[s[2]].cap/45)%8)}return S},
// Les armes par metier : c'est la premiere question qu'on se pose devant un etal
CATS={c:[['Balles',['pistolet','carabine','riveteuse','pm','fusil']],['Plombs',['chasse','dispersion']],['Longue portée',['precision','rail']],['Zone',['flamme','roquette','trou']]],v:[['De près',['lance','arc']],['À distance',['rayon','essaim']],['Zone',['plasma']],['Réacteurs',['noyau']]],f:[['Mêlée',['pieu','masse','bruleur']],['Tir',['rotatif','canon']],['Zone',['mortier','missiles']],['Boucliers',['bouclier']]],a:[['Ventouses',['ventouse']],['Frappes',['appui','fumigene','bombardier','guide','satellite']],['Postes',['poste','soin']],['Véhicules',['marcheur']]]},
CAPS_N=['nord','nord-est','est','sud-est','sud','sud-ouest','ouest','nord-ouest'],
rose=S=>`<svg class="rose" viewBox="-50 -50 100 100" role="img" aria-label="Directions d’où elles viennent">${[0,1,2,3,4,5,6,7].map(k=>{const a=k*PI/4,o=S.has(k),x=sin(a),y=-cos(a);return `<path d="M${x*12} ${y*12}L${x*(o?36:24)} ${y*(o?36:24)}" stroke="${o?'#e0654e':'rgba(235,228,214,.3)'}" stroke-width="${o?4:1.5}"/>`}).join('')}<text y="-40" text-anchor="middle" font-size="10" font-family="Barlow" font-weight="600" fill="#ebe4d6">N</text><circle r="4" fill="#8fb6bb"/></svg>`;
class Interface{
  constructor(){
    this.m=$('mire').getContext('2d');this.d=$('dirs').getContext('2d');for(const c of [$('mire'),$('dirs')]){const w=c.width;c.style.width=c.style.height=w/16+'rem';c.width=c.height=w*2;c.getContext('2d').scale(2,2)}this.L=[];this.tou=0;this.tue=0;this.tm={};this.V={};this.g=null;this.gt=0;this.o='mission';this.mt=0;this.ft=0;this.ven=[];this.mk=[];this.prA=0;this.maA=0;
    for(const [i,w,h] of [['mini',272,272],['cap',720,44],['taille',320,30]]){const c=$(i);c.width=w*2;c.height=h*2;c.getContext('2d').scale(2,2)}this.mc=$('mini').getContext('2d');this.cc=$('cap').getContext('2d');this.tc_=$('taille').getContext('2d');this.mf=document.createElement('canvas');this.mf.width=this.mf.height=544;
    this.mo=[];$('bau').innerHTML=Array.from({length:NBAU},()=>`<svg viewBox="0 0 24 24" aria-hidden="true"><path fill-rule="evenodd" d="${ICO.baudet}"/></svg>`).join('');
    addEventListener('click',e=>{const b=e.target.closest?.('button');if(b&&!b.muet){G_SON.ouvrir();G_SON.j(b.classList.contains('fort')&&SONS.ui_valide?'ui_valide':'ui_clic')}},true);addEventListener('pointerover',e=>{const b=e.target.closest?.('button');if(b&&b!==this.surv&&!b.disabled)G_SON?.j('ui_survol',.5);this.surv=b});
    const b=(i,f)=>$(i).addEventListener('click',f);
    b('bJouer',()=>G_P.entrerCamp());for(const q of document.querySelectorAll('[data-rap]'))q.addEventListener('click',()=>RAPPORT.ouvrir());b('bFini',()=>G_P.revenir());for(const q of document.querySelectorAll('#anse button,#tourB button'))this.repete(q,()=>q.dataset.r?G_PLAN.tourner(q.dataset.r*PAS_A):q.dataset.x?(G_PLAN.renoncer(),0):(G_PLAN[q.dataset.g](),0),!!q.dataset.r);for(const q of $('vueB').querySelectorAll('button')){const D_=q.dataset,fin=()=>{G_PLAN.cb={}};q.addEventListener('pointerdown',()=>{if(D_.c)G_PLAN.recentrer();else G_PLAN.cb=D_.ya?{ya:+D_.ya}:{d:+D_.d}});for(const e of ['pointerup','pointerleave','pointercancel'])q.addEventListener(e,fin)}b('bFerme',()=>G_P.revenir());for(const i of ['bRejouer','bReprendre'])b(i,()=>{G_PLAN?.quitter();G_P.commencer()});b('bPrendre',()=>G_P.revenir());b('bPartirV',()=>{G_P.revenir();G_P.lancerIci()});b('bCamp',()=>G_P.entrerCamp());b('bQuitter',()=>G_P.auCampP?G_P.titre():G_P.entrerCamp());b('bRetT',()=>{if(!G_P.occ){G_PLAN.quitter();G_P.titre()}});b('bSuite',()=>{if(!G_P.occ)G_P.campagne()});b('bRelancer',()=>G_P.relancer());for(const i of ['bCom','bCom2'])b(i,()=>this.commandes());for(const i of ['bReg','bReg2'])b(i,()=>this.reglages());for(const q of $('onglets').children)q.addEventListener('click',()=>this.onglet(q.dataset.o));
    addEventListener('keydown',e=>{if(e.repeat)return;const s=G_P?.etat;if(this.sur){if(e.code==='Escape')this.fermerPan();return}if(this.vue==='base'&&e.code==='Escape'){G_P.revenir()}else if(this.vue==='base'&&this.o==='armes'&&/^Digit[1234]$/.test(e.code)){this.si=min(+e.code[5]-1,G_P.K.emp-1);this.equiper()}else if(this.vue==='butin'&&['Space','Enter'].includes(e.code)&&this.aOuvrir){e.preventDefault();this.toutOuvrir()}else if(s==='jeu'&&(e.code==='Escape'||e.code==='KeyP')){liberer_();G_P.pauser()}else if(s==='pause'&&e.code==='Escape')G_P.relancer()});
    $('vue').addEventListener('click',()=>{if(G_P?.etat==='jeu'&&!capture)capturer()});
    const no=$('iNom');no.addEventListener('input',()=>{const S=G_P.prof.soldat;S.nom=no.value.replace(/[^\p{L}\p{N} .'’-]/gu,'').slice(0,14);G_P.sauver();this.plaque()});this.habiller();
  }
  txt(i,v){if(this.V[i]!==v){this.V[i]=v;$(i).textContent=v}}htm(i,v){if(this.V[i]!==v){this.V[i]=v;$(i).innerHTML=v}}sty(i,p,v){const k=i+p;if(this.V[k]!==v){this.V[k]=v;$(i).style[p]=v}}htm2(k,e,t){if(this.V[k]!==t){this.V[k]=t;e.innerHTML=t}}
  // ---------- Le chasseur : sa peinture est celle de l'interface, de l'armure, des armes et de ses allies
  habiller(){const S=G_P.prof.soldat,c=COULS[S.coul]||COULS[0],r=document.documentElement.style;r.setProperty('--arm',c[1]);r.setProperty('--armt',c[2]);r.setProperty('--emb',embUrl(S.emb));const k=new T.Color(c[1]);U.teinte.value.set(k.r*.95,k.g*.95,k.b*.95,S.coul?1:0);G_DRAPEAU?.peindre(c,EMBS[S.emb][1]);this.plaque()}
  // Ce que la classe a sous la main en mission, et le nombre de segments de son armure
  classeHud(){const cl=G_P.cl,F=tch('KeyF'),X=tch('KeyX'),L={c:[['bond','Espace'],['onde',F],['grenade',tch('KeyQ')],['foudre',X]],v:[['vol','Espace'],['elan','Maj'],['onde',F],['foudre',X]],f:[['vol','Espace'],['elan','Maj'],['onde',F],['foudre',X]],a:[['bond','Espace'],['onde',F],['marcheur',tch('KeyE')],['foudre',X]]}[cl].filter(([k])=>{const K=G_J.K;return k==='bond'?K.bonds>0:k==='onde'?K.rg>0:k==='grenade'?K.grenades>0:k==='vol'?cl==='f'?K.haut>0:K.rg>0:k==='elan'?cl==='f'?K.cote>0:K.rg>1:k==='foudre'?G_P.g>=3||G_P.atelier||G_P.d>0:true});$('moyens').innerHTML=L.map(([k,t])=>`<div data-k="${k}"><svg viewBox="0 0 24 24" aria-hidden="true"><path fill-rule="evenodd" d="${ICO[k]}"/></svg><u></u><b></b><span>${t}</span></div>`).join('');this.mo=[...$('moyens').children];for(const k in this.V)if(/^(mo|v\d|ar|ai|ja|sacs)/.test(k))delete this.V[k];$('vie').innerHTML='<i></i>'.repeat(G_J.vieM);$('vie').style.setProperty('--n',G_J.vieM);$('jauge').hidden=true;
    $('arme').innerHTML=(cl==='f'||cl==='a'?[0,1]:[0]).map(()=>'<div class="bras"><img alt=""><div><b class="mun"></b><i><u></u></i><span></span></div></div>').join('')+'<p id="sacs"></p>';$('arme').className=cl==='f'?'deux':'';this.br=[...$('arme').querySelectorAll('.bras')]}
  plaque(){$('quiN').textContent=G_P.prof.soldat.nom.trim()||G_P.K.nom}
  soldat(){const S=G_P.prof.soldat;$('iNom').value=S.nom;$('iNom').placeholder='Chasseur';const f=(i,L,k,h)=>{$(i).innerHTML=L.map((c,j)=>`<button data-j="${j}" class="${j===S[k]?'on':''}" title="${c[0]}" aria-label="${c[0]}" ${h(c,j)}</button>`).join('');for(const b of $(i).children)b.addEventListener('click',()=>{S[k]=+b.dataset.j;G_P.sauver();this.habiller();this.soldat();this.vigA=1})};f('couls',COULS,'coul',c=>`style="background:${c[1]}">`);f('embs',EMBS,'emb',(c,j)=>`><i class="emb" style="--emb:${embUrl(j).replace(/"/g,'&quot;')}"></i>`)}
  // Un bouton qu'on garde enfonce repete son geste
  repete(q,f,rep){let t=0;const fin=()=>{clearInterval(t);clearTimeout(t);t=0};q.addEventListener('pointerdown',e=>{if(e.button)return;e.preventDefault();fin();f();if(rep)t=setTimeout(()=>{t=setInterval(f,90)},330)});for(const e of ['pointerup','pointerleave','pointercancel'])q.addEventListener(e,fin);q.addEventListener('keydown',e=>{if(e.code==='Enter'||e.code==='Space'){e.preventDefault();e.stopPropagation();f()}})}
  ecran(n){appuis.length=0;this.vue=n;for(const i of ['titre','base','butin','pause','mort'])$(i).hidden=i!==n;$('hud').hidden=['titre','base'].includes(n);$('hud').classList.toggle('cache',n!=='jeu');this.alerter();if(this.sur)this.fermerPan();const P=G_P,p=P.prof;
    if(n==='titre'){const a=Object.keys(p.armes).length,v=Object.keys(p.fait).length;$('bJouer').textContent=v?'Reprendre le contrat':'Prendre le contrat';$('record').textContent=p.parties?nb(v)+(v>1?' missions tenues':' mission tenue')+' sur 45. '+a+(a>1?' armes':' arme')+' sur '+ARMES.length+'. '+nb(p.prises[p.cl])+' prises en '+CLASSES[p.cl].nom+'.':'Au clavier et à la souris, avec du son.'}
    if(n==='base'){liberer_();this.plaque();$('base').classList.toggle('plan',P.etat==='plan');$('bFerme').lastChild.textContent=P.etat==='plan'?'Reprendre':'Retour au camp';$('bFini').textContent=P.etat==='plan'?'Reprendre le combat':'Terminé';this.onglet(this.o);if(P.atelier&&!this.dit){this.dit=1;G_SON?.parler('editeur')}}if(n==='butin'){liberer_();this.releve()}if(n==='jeu'){this.ft=0;this.mt=0;this.ven.length=0;this.mk.length=0;this.prA=P.total;this.maA=P.mat;$('promis').classList.remove('vu');this.classeHud();this.plaque();}
    if(n==='pause'){G_P.auCampP=G_P.phase==='camp';$('bQuitter').textContent=G_P.auCampP?'Écran titre':'Abandonner la mission'}if(n==='mort'){liberer_();$('mortT').textContent=P.perdue?'Le camp est perdu':P.ecrase?'Écrasé':G_J.bourreau?'Dévoré':'Tombé';P.ecrase=0;const [m,q]=P.sauve||[0,0],d=P.debl||[];$('mortB').textContent=P.atelier?'Ta base est intacte : un défi ne coûte rien.':P.phase==='camp'?'Il ne t’avait rien fait. Tu n’as rien perdu, à part un peu de hauteur.':'Tu gardes la moitié de ce qui a été fait : '+nb(q)+(q>1?' prises':' prise')+' et '+nb(m)+' matériaux'+'. Le camp est resté comme avant la mission.'+(d.length?' Et une arme : '+PAR_ID[d[0].id].nom+'.':'')}
    const f=$(n)?.querySelector?.('button.fort');if(f&&n!=='jeu')setTimeout(()=>f.focus({preventScroll:true}),60)}
  // ---------- Le camp : quatre volets au-dessus du vrai
  onglet(o){if(!['mission','batir','armes','soldat'].includes(o))o='mission';/* Ouvert avant la fin des premiers portraits : on les termine d'abord */if(!this.vig&&(o==='armes'||o==='batir')&&this.itP){this.vn=(this.vn||0)+1;try{this.vignettes()}catch(e){console.warn('portraits',e)}}if(o!=='batir')G_PLAN?.quitter();if(this.o==='armes'&&o!=='armes'&&G_P.etat==='titre')G_P.rhabiller();if(this.vigA&&o!=='soldat'){this.vigA=0;this.vignettes(1)}this.o=o;$('base').classList.toggle('bat',o==='batir');for(const [i,k] of [['oMission','mission'],['oBatir','batir'],['oArmes','armes'],['oSoldat','soldat']])$(i).hidden=k!==o;for(const q of $('onglets').children)q.classList.toggle('on',q.dataset.o===o);this.caisse();const P=G_P;$('partir').hidden=o!=='mission';$('bPrendre').children[0].textContent=P.atelier?'Garder ce défi':'Accepter';{const h=o==='batir'?.9:P.B.h[0];if(P.etat==='titre'&&abs(P.h-h)>.01)P.heure(h,true)}if(o==='mission')this.mission();if(o==='batir')this.batir();if(o==='armes'){this.si=this.si??0;this.equiper()}if(P.etat==='titre'&&!P.atelier&&P.part===0)this.parole(o);if(o==='soldat')this.soldat()}
  caisse(){const P=G_P,c=$('caisse');c.style.visibility=P.atelier?'hidden':'';c.children[0].firstElementChild.textContent=nb(P.etat==='plan'?P.mat:P.camp.mat);c.children[1].firstElementChild.textContent=nb(P.prof.prises[P.cl]);const q=P.chantier||P.camp.base.some(o=>o.m)&&P.camp.mat>5||!P.atelier&&P.avancee()>0&&P.camp.mat>=30;$('onglets').children[2].classList.toggle('aff',!!q)}
  async changer(d,g,at){const P=G_P;if(P.occ)return;const avant=P.ch+'-'+P.d+P.atelier+P.g,J=G_J,pos=[J.p.x,J.p.z,J.lacet];P.d=d;P.g=g;P.atelier=!!at;P.prof.der=[d,g];P.sauver();if(avant!==P.ch+'-'+P.d+P.atelier+P.g){P.occ=P.part=1;await this.noir(1,170);P.occ=P.part=0;P.rebatir();J.p.set(pos[0],sol(pos[0],pos[1]),pos[1]);J.lacet=pos[2];this.onglet(this.o);if(at&&!this.dit){this.dit=1;G_SON?.parler('editeur')}this.noir(0,420)}else{P.heure(P.B.h[0],true);this.onglet(this.o)}}
  // La campagne est une carotte de forage : on descend
  mission(){
    const P=G_P;$('difs').hidden=!P.ouverte(1,0)&&!P.atelierOuvert&&!P.atelier;$('difs').innerHTML=DIF.map((d,i)=>P.ouverte(i,0)?`<button data-i="${i}" class="${i===P.d&&!P.atelier?'on':''}" title="${d.t}">${d.n}</button>`:'').join('')+(P.atelierOuvert?`<button data-i="3" class="${P.atelier?'on':''}" title="Ta base, tes règles">Défi</button>`:'');for(const b of $('difs').children)b.addEventListener('click',()=>{const i=+b.dataset.i;if(i===3)this.changer(P.sommet,NG-1,1);else this.changer(i,P.front(i))});
    $('carotte').hidden=P.atelier;$('defi').hidden=!P.atelier;
    const ou=B=>{const K=[...capsB(B)],q=CAPS_N[B.ty==='assaut'?round(VOIES[B.fr[0]].cap/45)%8:K[0]]||'ouest';return (/^[aeiouéèo]/.test(q)?'à l’':'au ')+q};
    if(!P.atelier){const fr=P.front(),fini=P.faite(P.d,NG-1),L=[];for(let g=fr;g>=0;g--)if(P.ouverte(P.d,g))L.push(g);$('carotte').innerHTML=L.map((g,i)=>{const B=BATAILLES[g],f=P.faite(P.d,g),a=B.ty==='assaut';return (i===0&&!fini?'<li class="ch_"><h3>À faire</h3></li>':i===(fini?0:1)?'<li class="ch_"><h3>Déjà faits. Les refaire rapporte un tiers des matériaux'+(sortie(P.g)?'':', et une sortie refaite affaiblit cet assaut')+'</h3></li>':'')+`<li class="${a?'as':''}"><button data-g="${g}" class="${g===P.g?'on ':''}${f?'faite':''}"><em>${g+1}</em><span>${B.nom}</span><small>${ou(B)}</small><small>${nb(effectifB(B,P.d))}</small></button></li>`}).join('');for(const b of $('carotte').querySelectorAll('button'))b.addEventListener('click',()=>this.changer(P.d,+b.dataset.g))}
    else this.defi();
    const B=P.B,D=(t,v)=>`<dt>${t}</dt><dd>${v}</dd>`,f=P.faite(P.d,P.g),N=P.camp.base.filter(o=>o.m).length;
    $('dBat').innerHTML=P.atelier?`<h2>Défi</h2><p>Sur la base que tu as dessinée, avec les armes que tu veux. L’Essaim est réglé pour le niveau ${P.cap}. Rien à gagner, rien à perdre.</p><dl>${D('Insectes',nb(P.prof.atelier.defi.n))}${D('Colosses',P.prof.atelier.defi.col)}${D('Ouvrages',P.camp.base.length)}</dl>`:`<p class="ty ${B.ty}">${B.ty==='assaut'?'Assaut. Elles viennent '+ou(B).replace('à l’','de l’').replace('au ','du ')+', tu défends le camp':'Sortie. Tu vas au-devant, '+ou(B)}</p><h2>${B.nom}</h2><p>${B.txt}</p><dl>${D('Insectes',nb(effectifB(B,P.d))+(P.rejeux&&B.ty==='assaut'?', '+8*P.rejeux+' % de moins grâce à tes sorties':''))}${B.sc.some(s=>s[4]?.tuer)?D('Cible','La pondeuse'):B.oeufs?D('Pontes à détruire',B.sc.reduce((n,s)=>n+(s[1]==='pondeuse'?s[3]:s[4]?.pontes||0),0)):''}${D(f?'Paie, déjà fait':'Paie',nb(round(MAT[P.g]*P.dif.mat*(f?REJOUE:1)))+' matériaux')}${D('On nous entend',B.ouie>1?'à '+B.ouie+' kilomètres':'à un kilomètre')}</dl>${B.ty==='assaut'&&!f&&P.niveau+3<P.cap?`<p class="conseil">Tes armes sont légères. Refais une sortie d’abord : tu y gagnes des prises, et cet assaut perd huit pour cent.</p>`:''}${P.chantier?`<div class="ch"><p>${ETATS[P.camp.etat+1].nom} attend d’être monté. Ça ne coûte rien.</p><button id="dMon">Voir le chantier</button></div>`:N?`<div class="ch"><p>${N>1?N+' ouvrages sont':'Un ouvrage est'} à terre. Tu peux ${N>1?'les':'le'} relever à moitié prix.</p><button id="dMon">Voir le camp</button></div>`:''}`;$('dMon')?.addEventListener('click',()=>this.onglet('batir'));$('dCl')?.addEventListener('click',()=>{this.onglet('armes');this.equiper('cl')});
  }
  defi(){const o=G_P.prof.atelier.defi,L=[['n','Insectes',50,6000,50,v=>nb(v)],['s','Soldates',0,40,1,v=>v+' %'],['a','Acideuses',0,20,1,v=>v+' %'],['col','Colosses',0,8,1,v=>v],['h','Heure',.4,14.4,.1,v=>v<2.2?'Après-midi':v<3.8?'Couchant':v<6.6?'Nuit':v<8.2?'Orage':v<9.3?'Avant l’aube':v<11.4?'Matin':v<13.3?'Midi':'Tempête de sable']];
    $('defi').innerHTML=`<p class="lab">Directions</p><div class="dirs">${NV.map(v=>`<button data-v="${v}" class="${o.V.includes(v)?'on':''}">${v}</button>`).join('')}</div>`+L.map(([k,n,a,b,p,f])=>`<label for="d_${k}">${n}<output id="do_${k}">${f(o[k])}</output></label><input type="range" id="d_${k}" min="${a}" max="${b}" step="${p}" value="${o[k]}">`).join('')+`<div class="dirs" style="margin-top:.8rem"><button data-x="sous" class="${o.sous?'on':''}">Sous la terre</button><button data-x="reine" class="${o.reine?'on':''}">La reine</button></div>`;
    for(const b of $('defi').querySelectorAll('button'))b.addEventListener('click',()=>{const v=b.dataset.v,x=b.dataset.x;if(x)o[x]=o[x]?0:1;else if(o.V.includes(v)){if(o.V.length>1)o.V=o.V.filter(q=>q!==v)}else o.V=NV.filter(q=>q===v||o.V.includes(q));G_P.sauver();this.mission()});for(const [k,,,,,f] of L)$('d_'+k).addEventListener('input',e=>{o[k]=+e.target.value;$('do_'+k).textContent=f(o[k]);if(k==='h')G_P.heure(o.h,true);G_P.sauver();clearTimeout(this.tm.de);this.tm.de=setTimeout(()=>{const d=$('dBat').querySelectorAll('dd');if(d[0]){d[0].textContent=nb(o.n);d[1].textContent=o.col}},120)})}
  // ---------- Batir : la palette en bas, la fiche de ce qu'on tient a gauche
  batir(){
    if(this.o!=='batir'||this.vue!=='base')return;const P=G_P,C=P.camp,p=G_PLAN;this.caisse();let ferm=0;
    $('outils').innerHTML=Object.entries(DEFENSES).filter(([,D])=>!D.vieux).map(([k,D])=>{const o=p.offre(k),f=o.etat==='ferme';if(f&&ferm++>1)return '';return `<button data-k="${k}" class="${o.etat==='ferme'?'ferme':o.etat==='cher'?'cher':o.etat==='plein'?'plein':''} ${p.k===k?'on':''}" ${f?'disabled':''}><img src="${this.vig?.[k]||''}" alt="">${D.nom}<small>${f?'Après '+D.des+(D.des>1?' missions':' mission'):o.etat==='plein'?'Au maximum':P.atelier?'':nb(o.prix)}</small></button>`}).join('')+(P.atelier&&!p.mission?'<i class="sep"></i>'+Object.entries(TERRE).map(([k,D])=>`<button data-k="${k}" class="pt ${p.k===k?'on':''}">${D.nom} le sol</button>`).join(''):'');
    for(const b of $('outils').querySelectorAll('button'))b.addEventListener('click',()=>{const k=b.dataset.k,o=TERRE[k]?null:p.offre(k);if(o&&o.etat!=='libre'){G_SON.j('ui_refus');p.renoncer();this.refusB(k,o);return}p.prendre(k)});
    $('tourB').hidden=!(p.k&&!TERRE[p.k])&&!p.dep;
    const mi=p.mission,n=C.base.length,mo=C.base.filter(o=>o.m),pr=mo.reduce((s,o)=>s+ceil(DEFENSES[o.k].prix/2),0),s=p.sel||p.dep,k=p.k,F=$('fOuv'),bt=(i,t,x='')=>`<button id="${i}" ${x}>${t}</button>`;let h;
    if(k&&TERRE[k])h=`<h2>${TERRE[k].nom}</h2><p>${TERRE[k].txt}</p>`;
    else if(k||p.dep){const D=DEFENSES[k||p.dep.k];h=`<h2>${D.nom}</h2><p>${D.txt}</p><p>${p.dep?'Clique à sa nouvelle place.':'Clique sur le sol pour poser. Garde le bouton enfoncé et tourne la souris pour orienter.'}</p>`}
    else if(s){const D=DEFENSES[s.k];h=`<h2>${D.nom}</h2><p>${s.m?'À terre depuis la dernière mission.':D.txt}</p>${s.m?'<nav>'+bt('fRel','Relever, '+nb(ceil(D.prix/2)),C.mat<ceil(D.prix/2)||!P.atelier&&!P.place(s.k,C.base)?'disabled':'class="fort"')+bt('fVen',s.g?'Déblayer':'Déblayer, +'+nb(P.valeur(s)))+'</nav>':''}`;$('anse').querySelector('small').textContent=P.atelier?'':'+'+nb(p.rend(s))}
    else if(mi)h=`<h2>${p.poses.length?'Et ensuite ?':'Construire'}</h2><p>Rien ne bouge pendant que tu bâtis. Choisis un ouvrage en bas, puis clique sur le sol.</p><p>Tourelles : ${G_TOURS.feux} sur ${G_BASE.N.feu}.</p>`;
    else{const N=G_BASE.N,fe=C.base.filter(o=>DEFENSES[o.k].feu&&!o.m).length,al=C.base.filter(o=>DEFENSES[o.k].allie&&!o.m).length,ref=!P.atelier&&P.d>0&&!n&&P.ch>=2&&P.prof.camp[P.d-1].base.length;
      h=P.atelier?`<h2>Ta base</h2><p>${n} ${n>1?'ouvrages':'ouvrage'} sur ${OUV_MAX}. Tout est gratuit, partout où tu veux.</p><p class="lab">Le puits</p><nav id="fEt">${ETATS.map((c,i)=>`<button data-i="${i}" title="${c.nom}" class="${i===C.etat?'fort':''}">${i+1}</button>`).join('')}</nav><p class="lab">Plans enregistrés</p>${[0,1,2].map(i=>`<nav style="margin-top:.35rem"><button data-g="${i}">Garder en ${i+1}</button><button data-c="${i}" ${P.prof.plans[i]?'':'disabled'}>Ouvrir le ${i+1}${P.prof.plans[i]?', '+P.prof.plans[i].base.length+' ouvrages':''}</button></nav>`).join('')}<nav>${bt('fPar','Partager')+bt('fRep','Partir de ma campagne')+bt('fRas','Tout raser',n||C.sol.length?'':'disabled')}</nav>`
        :`${P.chantier?`<div class="ch"><h2>${ETATS[C.etat+1].nom}</h2><p>${ETATS[C.etat+1].txt}</p>${bt('fMon','Monter','class="fort"')}</div>`:''}<h2>${P.chantier?'Le camp':ETATS[C.etat].nom}</h2><p>${n?n+(n>1?' ouvrages':' ouvrage')+(mo.length?', dont '+mo.length+' à terre':', tout tient')+'.':P.avancee()?'Rien de bâti pour l’instant. Choisis en bas, puis clique sur le sol.':'Il n’y a encore rien pour bâtir. Tiens la première mission : les Baudets remonteront de quoi commencer.'}</p>${P.avancee()?`<p>Tourelles : ${fe} sur ${N.feu}.${N.allies?' Alliés : '+al+' sur '+N.allies+'.':''} Baudets : ${N.baudets}.</p>`:''}<nav>${mo.length?bt('fTout','Tout relever, '+nb(pr),C.mat>=3?'class="fort"':'disabled'):''}${ref?bt('fRef','Reprendre mon plan précédent'):''}</nav>`}
    if(mi?p.poses.length&&!k&&!p.dep:p.pile.length)h=h.replace(/<\/nav>$/,'')+(/<\/nav>$/.test(h)?'':'<nav>')+bt('fAnn','Défaire')+'</nav>';F.innerHTML=h;
    const c=(i,f)=>$(i)?.addEventListener('click',f);c('fMon',()=>this.chantier());c('fRel',()=>p.relever([s]));c('fVen',()=>p.vendre());c('fTout',()=>p.relever([...mo].sort((a,b)=>(a.h||0)-(b.h||0))));c('fAnn',()=>p.annuler());c('fPar',()=>this.partager());c('fRas',()=>{p.garder();C.base.length=0;C.sol.length=0;G_P.sauver();p.refaire();this.batir()});c('fRep',()=>{p.garder();const K=P.prof.camp[P.d];C.base=K.base.map(({m,...o})=>({...o}));C.etat=K.etat;G_P.sauver();p.refaire();this.batir()});c('fRef',()=>{p.garder();C.base=P.prof.camp[P.d-1].base.map(({m,...o})=>({...o,m:1,g:1}));G_P.sauver();p.refaire();this.batir()});
    for(const b of F.querySelectorAll('#fEt button'))b.addEventListener('click',async()=>{C.etat=+b.dataset.i;G_P.sauver();await this.noir(1,150);p.refaire();this.batir();this.noir(0,350)});for(const b of F.querySelectorAll('[data-g]'))b.addEventListener('click',()=>{P.prof.plans[+b.dataset.g]={nom:'Plan '+(+b.dataset.g+1),base:C.base.map(o=>({...o})),sol:C.sol.map(o=>({...o})),etat:C.etat};G_P.sauver();this.batir()});for(const b of F.querySelectorAll('[data-c]'))b.addEventListener('click',()=>this.ouvrirPlan(P.prof.plans[+b.dataset.c]));
    this.htm('aideP',(s&&!p.dep&&!s.m?'Les flèches le tournent. Tire-le pour le déplacer.<br>':k||p.dep?'<kbd>Clic droit</kbd> reposer l’outil<br>':'Clique un ouvrage déjà posé pour le tourner, le déplacer ou le démonter.<br>')+`<kbd>${deplac()}</kbd> ou glisser : bouger la vue<br><kbd>Clic droit</kbd> maintenu : la tourner. Molette : approcher`);
  }
  // Le puits monte d'un etat : les pieces arrivent morceau par morceau, du bas vers le haut
  async elever(E0,net=0){const avant=new Set(E0.pieces.map(q=>q[0])),L=G_FORT.E.filter(e=>e.nom.startsWith('puits')&&!avant.has(e.nom)),M_=[];for(const e of L){e.C.forEach((c,i)=>M_.push([e.y+c.c[1],e,i]));e.masque=0;e.vif=0}M_.sort((a,b)=>a[0]-b[0]);G_SON.j(SONS.derrick_monte?'derrick_monte':'construire',1);const pas=min(150,(net||2600)/max(1,M_.length));for(const [,e,i] of M_){e.masque|=1<<i;e.vif++;const w=e.monde(e.C[i].c,new V3());G_FX.poussiere(w.x,w.y-.4,w.z,1.4,4);for(let q=0;q<7;q++)G_FX.p(ETINCELLE,w.x,w.y,w.z,autour0(4),hasard(0,5),autour0(4),.5,.03,.01,2.6,2.0,1.1,1,1,14,.03);if(random()<.45)G_SON.j('construire',.35,hasard(.85,1.2));if(G_P.phase!=='vague')await pause(pas)}G_FORT.sale(0,0,12)}
  async chantier(){const P=G_P,p=G_PLAN;if(p.anim||!P.monter())return;p.quitter();p.anim=1;p.pile.length=0;for(const i of ['fOuv','basB','aideP','vueB'])$(i).style.visibility='hidden';p.refaire();p.x=0;p.z=0;await this.elever(ETATS[P.camp.etat-1],3600);await pause(700);p.anim=0;for(const i of ['fOuv','basB','aideP','vueB'])$(i).style.visibility='';this.batir()}
  // Les fleches suivent l'ouvrage choisi ; la bulle, sous la souris, dit pourquoi on ne peut pas poser
  anse(o,bul){const a=$('anse'),b=$('bulle'),W=innerWidth,Hh=innerHeight;if(a.hidden!==!o)a.hidden=!o;if(o){const w=a.offsetWidth,h=a.offsetHeight,x=lim(o[0]-w/2,12,W-w-12),y=lim(o[1]+Hh*.055,Hh*.10,Hh*.80-h);a.style.transform=`translate(${x.toFixed(0)}px,${y.toFixed(0)}px)`}
    const t=performance.now(),tx=bul||(this.buT_>t?this.buX:'');if(b.hidden!==!tx)b.hidden=!tx;if(tx){if(this.V.bu!==tx){this.V.bu=tx;b.textContent=tx}const w=b.offsetWidth;b.style.transform=`translate(${lim(G_PLAN.sx+18,8,W-w-8).toFixed(0)}px,${lim(G_PLAN.sy+20,8,Hh-50).toFixed(0)}px)`}}
  trouve(a,b){const e=$('trouve');e.children[0].textContent=a;e.children[1].textContent=b;e.style.opacity=1;clearTimeout(this.tm.tr);this.tm.tr=setTimeout(()=>e.style.opacity=0,2400+b.length*55)}
  refusB(k,o){const D=DEFENSES[k];$('fOuv').innerHTML=`<h2>${D.nom}</h2><p>${D.txt}</p><p>${o.etat==='cher'?'Il te manque '+nb(o.prix-G_P.camp.mat)+' matériaux.':D.feu?'Le camp ne peut pas alimenter une tourelle de plus. Il faut un puits plus grand.':D.allie?'Le camp ne peut pas entretenir un allié de plus. Il faut un puits plus grand.':'Tu en as posé le maximum.'}</p>`}
  pourquoi(t){if(t)noter('refus : '+t);this.buX=t||'';this.buT_=performance.now()+1800}
  async ouvrirPlan(q){if(!q)return;const C=G_P.camp;G_PLAN.garder();C.base=nettoyerBase(q.base).map(({m,...o})=>o);C.sol=nettoyerSol(q.sol);C.etat=q.etat??4;G_P.sauver();await this.noir(1,150);G_PLAN.refaire();this.batir();this.noir(0,350)}
  // Un plan tient dans une ligne de texte
  partager(){if(G_PLAN.dep)G_PLAN.lacher();const C=G_P.camp,K=Object.keys(DEFENSES),W=Object.keys(TERRE),r=v=>round(v*100)/100,t='ESC8.'+btoa(JSON.stringify([C.etat,C.base.map(o=>[o.k,r(o.x),r(o.s),r(o.a),r(o.h||0)]),C.sol.map(o=>[W.indexOf(o.t),r(o.x),r(o.s)])]));
    this.pan(`<h2>Partager un plan</h2><p style="margin:1rem 0">Copie ce texte pour donner ta base à quelqu’un. Colle le sien à la place pour l’ouvrir.</p><input type="text" id="p_t" value="${t}" aria-label="Texte du plan"><p id="p_m" style="margin:.8rem 0 1.2rem;min-height:1.5em;color:var(--os2)"></p><nav style="margin-bottom:.5rem"><button id="p_c">Copier</button><button id="p_o" hidden>Ouvrir ce plan</button></nav>`);
    const i=$('p_t');let q=null;i.addEventListener('focus',()=>i.select());$('p_c').addEventListener('click',async()=>{try{await navigator.clipboard.writeText(i.value);$('p_m').textContent='Copié.'}catch{i.select();$('p_m').textContent='Fais Ctrl + C pour copier.'}});i.addEventListener('input',()=>{q=null;try{const v=i.value.trim();const V6=['sacs','barricade','mitrailleuse','plancher','eclaireur','mur','mine','flammes','robot','mortier','bobine'];if(v!==t&&/^ESC[678]\./.test(v)){const [e,b,s]=JSON.parse(atob(v.slice(5)));q={etat:lim(+e|0,0,4),base:nettoyerBase(b.map(([k,x,s,a,h])=>({k:typeof k==='string'?k:V6[k],x,s,a,h}))),sol:nettoyerSol(s.map(([k,x,s])=>({t:W[k],x,s})))}}}catch{q=null}$('p_o').hidden=!q;$('p_m').textContent=q?'Un plan de '+q.base.length+' ouvrages.':i.value.trim()===t?'':'Ce texte n’est pas un plan du jeu.'});$('p_o').addEventListener('click',()=>{const w=q;this.fermerPan();this.ouvrirPlan(w)})}
  pips(v,av=v,max=EMAX){let h='';for(let i=0;i<max;i++)h+=`<i class="${i<min(v,av)?'p':i<v?'g':''}"></i>`;return `<span class="et" role="img" aria-label="${v} sur ${max}">${h}</span>`}
  // ---------- La classe, ses emplacements, puis le registre de ses armes, dans l'ordre des prises
  equiper(sel){
    const P=G_P,K=P.K,E=P.equipement(),pr=P.prof.prises[P.cl],su=P.suivante;this.si=lim(this.si??0,0,K.emp-1);
    $('classes').innerHTML=CLE.map(k=>{const c=CLASSES[k],la=P.armureLa(k),g=P.rang(k),su_=la&&P.suite(k);return `<button data-k="${k}" class="${k===P.cl?'on':''}${la?'':' absente'}"><img src="${this.vig?.['cl_'+k]||''}" alt=""><b>${c.nom}</b><em>${la?`<i class="rg">${[0,1,2,3].map(i=>'<u class="'+(i<=g?'p':'')+'"></u>').join('')}</i>${su_?.etat==='libre'?'<span>Pièce prête</span>':''}`:'Après '+ARMURES[k].des+' missions'}</em></button>`}).join('');for(const b of $('classes').children){const k=b.dataset.k;b.addEventListener('click',()=>{if(!P.armureLa(k)){G_SON.j('ui_refus');this.ficheClasse(k);return}if(P.classe(k)){this.si=0;P.rhabiller();G_SON.j(SONS.armure_montee?'armure_montee':'change',.8);this.caisse();this.plaque()}this.equiper('cl')});b.addEventListener('mouseenter',()=>this.ficheClasse(k))}
    $('slots').className='n'+K.emp;$('slots').innerHTML=K.noms.map((nomE,i)=>{const id=E[i],a=id&&PAR_ID[id];return a?`<button data-i="${i}" class="${i===this.si?'on':''}"><em>${nomE}</em><img src="${this.vig?.[a.f]||''}" alt=""><b>${a.nom}</b><span>Niveau ${a.n}, étoiles ${etoiles(P.prof.armes[id].e)} sur ${etMax(a)}</span></button>`:`<button data-i="${i}" class="vide ${i===this.si?'on':''}"><em>${nomE}</em>Libre</button>`}).join('');
    for(const b of $('slots').children){b.addEventListener('click',()=>{this.si=+b.dataset.i;this.equiper(E[this.si])});b.addEventListener('contextmenu',()=>{if(P.retirer(+b.dataset.i)){G_SON.j('change',.7);this.equiper()}})}
    const cats=CATS[P.cl];this.cat=this.catCl===P.cl?this.cat??-1:-1;this.catCl=P.cl;const va=a=>vaDans(a.id,P.cl,this.si)||P.cl==='f';if(this.cat>=0&&!PRISES_CL[P.cl].some(a=>va(a)&&cats[this.cat][1].includes(a.f)))this.cat=-1;
    $('cats').innerHTML='<button data-c="-1" class="'+(this.cat<0?'on':'')+'">Toutes</button>'+cats.map(([n,F],i)=>{const L=PRISES_CL[P.cl].filter(a=>F.includes(a.f)),q=L.filter(a=>P.prof.armes[a.id]).length;return `<button data-c="${i}" class="${this.cat===i?'on':''}" ${L.some(va)?'':'disabled'}>${n}<small>${q} sur ${L.length}</small></button>`}).join('');for(const b of $('cats').children)b.addEventListener('click',()=>{this.cat=+b.dataset.c;this.equiper(sel)});
    const T_=this.tri??={k:'n',s:-1},M_=new Map(),val=a=>{let v=M_.get(a.id);if(!v)M_.set(a.id,v=this.ligneArme(a));return v},L=PRISES_CL[P.cl].filter(a=>va(a)&&(this.cat<0||cats[this.cat][1].includes(a.f))).sort((a,b)=>{const x=P.prof.armes[a.id]?1:0,y=P.prof.armes[b.id]?1:0;if(x!==y)return y-x;if(!x)return a.pr-b.pr;if(T_.k==='nom')return a.nom.localeCompare(b.nom,'fr')*T_.s;return ((val(a)[T_.k]??-1)-(val(b)[T_.k]??-1))*T_.s||b.n-a.n}),av=PRISES_CL[P.cl].filter(a=>P.prof.armes[a.id]).reduce((m,a)=>max(m,a.pr),0);
    const COL=[['nom','Arme'],['n','Niv.'],['deg','Dégâts'],['cad','Cadence'],['dps','Par seconde'],['charg','Chargeur'],['port','Portée'],['zone','Zone'],['et','Étoiles']],d1=(v,n=0)=>v===null||v===undefined?'–':v>=100?nb(v):v.toFixed(n||(v<10?1:0)).replace('.',',').replace(/,0$/,'');
    $('lArm').innerHTML=`<h3>${su?nb(pr)+(pr>1?' prises':' prise')+'. '+su.nom+' à '+nb(su.pr):nb(pr)+' prises. Toutes les armes de cette classe sont débloquées'}</h3><div class="reg"><u style="transform:scaleX(${su?lim((pr-av)/(su.pr-av),0,1).toFixed(3):1})"></u></div><table><thead><tr>${COL.map(([k,n])=>`<th><button data-t="${k}" class="${T_.k===k?T_.s>0?'mo':'de':''}">${n}</button></th>`).join('')}</tr></thead><tbody>${L.map(a=>{const o=P.prof.armes[a.id],i=E.indexOf(a.id),v=val(a);return `<tr data-id="${a.id}" tabindex="0" class="${o?i>=0?'porte':'':'non'+(su===a?' proche':'')}"><td><img src="${this.vig?.[a.f]||''}" alt=""><b>${a.nom}</b><em>${i>=0?(K.noms[i]==='Arme'||K.noms[i]==='Appel'?'Équipée':K.noms[i]):o?FAM[a.f].nom:nb(a.pr)+' prises'}</em></td><td>${a.n}</td><td>${d1(v.deg)}${v.mul>1?'<i>×'+v.mul+'</i>':''}</td><td>${d1(v.cad,1)}</td><td>${d1(v.dps)}</td><td>${d1(v.charg)}</td><td>${v.port?d1(v.port)+' m':'–'}</td><td>${v.zone?d1(v.zone,1)+' m':'–'}</td><td>${o?`<span class="jet"><u style="width:${100*v.et/etMax(a)}%"></u></span>${v.et}`:''}</td></tr>`}).join('')}</tbody></table>`;for(const b of $('lArm').querySelectorAll('th button'))b.addEventListener('click',()=>{const k=b.dataset.t;T_.s=T_.k===k?-T_.s:k==='nom'?1:-1;T_.k=k;this.equiper(sel)});
    for(const b of $('lArm').querySelectorAll('tbody tr')){const id=b.dataset.id;b.addEventListener('keydown',e=>{if(e.code==='Enter')b.click()});b.addEventListener('click',()=>{const r=P.porter(id,this.si);if(r!==false){G_SON.j('change');const n=P.equipement(),q=n.findIndex((x,i)=>!x&&vaDans(id,P.cl,i));if(q>=0)this.si=q;this.equiper(id)}else{G_SON.j('ui_refus');this.fiche(id)}});for(const e of ['mouseenter','focus'])b.addEventListener(e,()=>this.fiche(id))}
    if(sel==='cl')this.ficheClasse(P.cl);else this.fiche(sel||E[this.si]||E.find(Boolean));
  }
  // Les chiffres d'une arme, telle qu'on la possede. null : la colonne n'a pas de sens pour elle
  ligneArme(a){const e=G_P.prof.armes[a.id]?.e||{},S=valeurs(a,e),F=FAM[a.f],muet=F.passif||F.vehicule||a.f==='bouclier'||a.f==='soin',mul=(S.plomb||1)*(S.salve||1)*(F.appel?1:S.obus||1),ap=F.appel,con=!ap&&S.charg>1;return {n:a.n,et:etoiles(e),deg:muet?null:S.deg,mul,cad:muet||ap?null:S.cad,dps:muet||ap?null:S.deg*mul*(con?S.charg/(S.charg/S.cad+S.rech):S.charge?1/(1/S.cad+S.charge*.6):S.cad),charg:con?S.charg:null,port:muet||S.port<1?null:S.port,zone:S.zone||S.eclat||null}}
  ficheClasse(k){const c=CLASSES[k],P=G_P,p=P.prof,n=PRISES_CL[k],o=n.filter(a=>p.armes[a.id]).length,A=ARMURES[k],la=P.armureLa(k),g=P.rang(k),r=A.r[g],q=la?P.suite(k):null;$('fArm').innerHTML=`<p class="ty">${la?'État '+(g+1)+' sur 4 : '+r.nom.toLowerCase():'Pas encore arrivée'}</p><h2>${c.nom}</h2><p>${la?r.txt:'Son portant est vide. Le Comptoir la livrera après '+A.des+' missions tenues.'} ${la&&r.plane?'':c.txt}</p><table><tr><td>Armure</td><td>${r.vie} segments</td></tr><tr><td>Pour aller vite</td><td>${{c:r.bonds?r.bonds+(r.bonds>1?' bonds':' bond'):'Tes jambes',v:r.plane?'Un grand saut, et planer':g<2?'Un vol bref':'Le vol et les élans',f:!r.cote?'Rien':r.haut?'Vérins de côté et vers le haut':'Vérins de côté',a:r.bonds?r.bonds+(r.bonds>1?' bonds':' bond'):'Tes jambes'}[k]}</td></tr>${k==='c'?`<tr><td>Grenades</td><td>${r.grenades||'Aucune'}</td></tr>`:''}<tr><td>Armes débloquées</td><td>${o} sur ${n.length}</td></tr></table>${q?`<div class="mo"><p><b>${q.r.nom}</b> ${q.r.txt}</p><button id="aMon" class="fort" ${q.etat==='libre'?'':'disabled'}>${q.etat==='ferme'?'Après '+q.r.des+' missions':'Monter, '+nb(q.r.prix)+' matériaux'}</button></div>`:la&&!P.atelier?'<p class="mo">Armure complète.</p>':''}`;$('aMon')?.addEventListener('click',()=>{const av=P.K.grenades;if(!P.monterArmure(k)){this.parole('armes','cal_refus');return}if(k===P.cl)P.rhabiller();G_SON.j(SONS.armure_montee?'armure_montee':'ui_achat',1);this.parole('armes',P.K.grenades&&!av?'cal_grenade':'cal_armure');this.caisse();this.equiper('cl')})}
  valeur(k,S){const v=S[k],d=(x,n=1)=>x.toFixed(n).replace('.',',').replace(/,0+$/,'');return k==='cout'?d(v)+(S.acc?' par recharge':''):k==='verrou'?v+' cibles':k==='cap'?round(v)+' unités':k==='vol'?d(24*v)+' par s':k==='rec'?d(25*v)+' par s':k==='panne'?d(S.cap/(36*v*S.rec))+' s':k==='dur'?nb(v):k==='cr'?nb(v)+' prises':k==='tps'?d(v)+' s':k==='obus'?v:k==='vie'?nb(2600*v):k==='deg'?nb(v)+(S.plomb>1?' × '+S.plomb:''):k==='cad'?d(v)+' par s':k==='charg'?S.f0==='flamme'||S.f0==='bruleur'||S.f0==='rayon'?d(v/S.cad)+' s':v:k==='rech'?d(v)+' s':k==='disp'?d(v*1000)+' mrad':k==='zone'||k==='large'?d(v)+' m':k==='port'?round(v)+' m':k==='perce'?v+' corps':k==='sauts'?v+' corps':v}
  fiche(id){const a=PAR_ID[id];if(!a)return;const o=G_P.prof.armes[id],e=o?.e||{},S=valeurs(a,e),X=valeurs(a,Object.fromEntries(a.car.map(k=>[k,EMAX])));S.f0=X.f0=a.f;$('fArm').innerHTML=`${this.vig?.[a.f]?`<img src="${this.vig[a.f]}" alt="" style="${o?'':'filter:brightness(0) opacity(.5)'}">`:''}<h2>${a.nom}</h2><p>${a.txt}${a.cl==='f'?' '+({cote:'Son propulseur pousse de côté.',haut:'Son propulseur pousse vers le haut.'}[FAM[a.f].pou]||'Cette arme n’a pas de propulseur.'):''}</p>${o?`<table>${a.car.map(k=>`<tr><td>${CAR[k].nom}</td><td>${this.valeur(k,S)}</td><td>${this.pips(e[k]||0)}</td><td>${(e[k]||0)>=EMAX?'au maximum':this.valeur(k,X)}</td></tr>`).join('')}</table>`:`<p>Débloquée à ${nb(a.pr)} prises. Il en manque ${nb(max(0,a.pr-G_P.prof.prises[a.cl]))}.</p>`}`}
  // ---------- Le releve : les comptes, ligne par ligne, puis l'armurier
  releve(){
    const P=G_P,L=P.recu||[],B=P.bilanB,ch=P.ch,chg=!P.atelier&&P.ch0!==undefined&&ch>P.ch0;$('buT').textContent=P.atelier?'Défi tenu':P.B.reine?'L’eau est à eux':chg?CHAPITRES[ch].nom:'Mission tenue';$('buB').textContent=P.atelier?nb(P.tues)+' insectes.':chg?CHAPITRES[ch].txt:P.B.nom+'. Le forage est à '+round(G_FORAGE.d1??PROF[P.g])+' mètres.';
    const l=(t,v,c='')=>`<dt>${t}</dt><dd class="${c}" data-v="${v}">0</dd>`;$('comptes').innerHTML=l('Insectes abattus',P.tues)+(P.atelier?'':l('Prises de ta main',round(P.pr)))+(P.colo?l(P.colo>1?'Colosses':'Colosse',P.colo):'')+(B?l('Matériaux livrés',B.gagne,'m')+(B.soute?l('En soute, à vendre au Comptoir',B.soute,'m'):'')+(B.tombe?l(B.tombe>1?'Ouvrages à terre':'Ouvrage à terre',B.tombe):''):'');
    // Une arme revisee plusieurs fois ne tient que sur une ligne
    const G=[];for(const r of L){const g=G.find(q=>q.id===r.id&&!q.prem);if(g&&!r.prem){g.ap=r.ap;g.gain+=r.gain;g.fois++;g.plein&&=r.plein;g.reste=r.reste}else G.push({...r,av0:r.av,fois:1})}G.sort((a,b)=>(b.prem||0)-(a.prem||0));
    $('cartes').innerHTML=G.map(r=>{const a=PAR_ID[r.id],au=a.cl!==P.cl;return r.prem?`<div class="carte neuve"><img src="${this.vig?.[a.f]||''}" alt=""><div><b>${a.nom}</b><em>${a.txt}</em></div><p><span>${au?CLASSES[a.cl].nom+', niveau':'Niveau'} ${a.n}</span></p></div>`:`<div class="carte ${r.gain?'gagne':''}"><img src="${this.vig?.[a.f]||''}" alt=""><div><b>${a.nom}</b><em>${r.plein?'Déjà parfaite':r.gain?'Révisée. '+(r.gain>1?r.gain+' étoiles gagnées':'Une étoile gagnée'):'Révisée, rien de mieux. Étoile sûre dans '+r.reste+(r.reste>1?' révisions':' révision')}</em></div><p>${a.car.filter(k=>(r.ap[k]||0)>(r.av0[k]||0)).slice(0,3).map(k=>`<span>${CAR[k].nom}</span>${this.pips(r.ap[k]||0,r.av0[k]||0)}`).join('')}</p></div>`}).join('');
    const C=[...$('cartes').children],DT=[...$('comptes').querySelectorAll('dt')],DD=[...$('comptes').querySelectorAll('dd')];let i=0;clearTimeout(this.bt);const h=$('butin').querySelector('nav');h.style.visibility='hidden';$('bSuite').textContent='Retour au camp';{const n=P.front(),K=BATAILLES[n],fini=P.faite(P.d,NG-1);$('suivT').innerHTML=P.atelier?'':fini?'La campagne est finie. Tu peux refaire n’importe quelle mission aux Contrats.':(P.chantier?ETATS[P.camp.etat+1].nom+' est prêt à monter, à la foreuse. ':'')+'Mission suivante : <b>'+(n+1)+'. '+K.nom+'</b>'}$('bRejouer').textContent=P.atelier?'Relancer le défi':'Rejouer cette mission';
    const compter=(e,net)=>{const v=+e.dataset.v,t0=performance.now(),D=min(900,240+v*3);if(net){e.textContent=nb(v);return}const pas=()=>{if(e.fini)return;const u=min(1,(performance.now()-t0)/D),q=1-(1-u)**3;e.textContent=nb(v*q);if(u<1)requestAnimationFrame(pas)};pas()};
    const ouvrir=()=>{if(i<DT.length){DT[i].classList.add('vu');DD[i].classList.add('vu');compter(DD[i]);G_SON.j(SONS.ui_prise?'ui_prise':'ui_clic',.6);i++;this.bt=setTimeout(ouvrir,330);return}const k=i-DT.length;if(k>=C.length){this.aOuvrir=0;h.style.visibility='';$('bSuite').focus();return}const c=C[k],r=G[k];i++;c.classList.add('vue');c.scrollIntoView({block:'nearest'});G_SON.j(r.prem?SONS.ui_debloque?'ui_debloque':'ui_achat':r.gain?'etoile':'ui_survol',r.prem?.9:.45);this.bt=setTimeout(ouvrir,r.prem?1300:r.gain?460:320)};this.aOuvrir=1;this.toutOuvrir=()=>{clearTimeout(this.bt);DD.forEach(e=>{e.fini=1;compter(e,1)});for(const e of [...DT,...DD])e.classList.add('vu');for(const c of C)c.classList.add('vue');i=DT.length+C.length;ouvrir()};$('butin').onclick=e=>{if(this.aOuvrir&&!e.target.closest('button'))this.toutOuvrir()};this.bt=setTimeout(ouvrir,420);
  }
  // Le navigateur refuse d'enregistrer : on le dit tant que c'est vrai, avec de quoi sauver la partie
  alerter(neuf){const a=$('alerte');if(neuf)a.querySelector('button').textContent='Copier ma sauvegarde';a.hidden=!G_P.ko||this.vue==='jeu';if(!a.hidden&&!a.pret){a.pret=1;a.querySelector('button').addEventListener('click',async e=>{const b=e.target;try{await navigator.clipboard.writeText(G_P.exporter());b.textContent='Copié'}catch{b.textContent='Copie refusée. Passe par Réglages'}})}}
  noir(v,ms){const n=$('noir');n.style.transition='opacity '+ms+'ms';n.style.opacity=v;return pause(ms+20)}
  // ---------- Panneaux
  commandes(cl=G_P.cl){const E=tch('KeyE'),C={c:[['Maj','Courir. Lancé, tu renverses les ouvrières d’un coup d’épaule'],['Espace','Sauter. Avec des propulseurs : bondir, et encore en l’air'],['Clic gauche','Tirer'],['Clic droit','Viser'],['1  2  3, molette','Changer d’arme. Celle que tu ranges continue de se recharger'],[tch('KeyQ')+', '+tch('KeyG')+' ou clic molette','Grenade, avec l’armure à ceinture. Maintiens pour voir la courbe, relâche pour lancer']],
    v:[['Espace','Maintenu : planer, puis voler quand le réacteur est monté. La jauge se vide'],['Maj','Élan, au sol ou en l’air, dans la direction demandée'],['Clic gauche','Tirer. Lance et bombe de plasma : maintiens pour charger, relâche'],['Clic droit','Viser'],['1  2, molette','Changer d’arme'],['Jauge à zéro','Panne : elle tombe, et plus rien ne se recharge avant que la jauge soit pleine. Un rayon ou un arc déjà chargé tire encore']],
    f:[['Clic gauche','Le bras gauche'],['Clic droit','Le bras droit'],['1  2, molette','Changer de paire'],['Maj','Propulseur de côté, s’il y a un pieu, une masse ou un brûleur dans la paire'],['Espace','Propulseur vers le haut, avec un bouclier, un rotatif ou des missiles. Sinon, un petit saut'],['Bouclier','Levé juste avant le coup, il le renvoie']],
    a:[['Clic gauche','Tirer, ou appeler. Bombardiers : maintiens pour tracer la ligne'],['Clic droit','Faire sauter les ventouses'],['1  2  3  4, molette','Changer d’appel'],['Maj, Espace','Courir, bondir'],[E,'Monter dans le marcheur, en descendre'],['Dans le marcheur','Clic gauche : canon. Clic droit : missiles. Espace : bond']]}[cl],
    G=[[deplac(),'Se déplacer'],...C,[tch('KeyR'),'Recharger'],[tch('KeyF'),'Onde de choc. Et poignarder quand tu es saisi : maintiens'],[tch('KeyX'),'Foudre, quand elle est pleine. Guide-la du regard'],[tch('KeyT'),'Construire, au camp comme en mission. Tout se fait à la souris, et le combat attend'],[E+' au camp','Parler à un vendeur, enfiler une armure, vendre au vaisseau. Maintenu : démarrer la foreuse, fouiller une épave'],['Tab','Au camp : rouvrir le dernier comptoir sans marcher'],['F8','Signaler un bug, avec une image et l’état du jeu'],[E+' maintenu, ou Entrée','Mission tenue : rentrer, ou en reprendre une vague']];
    this.pan('<h2>Commandes</h2><nav class="clc">'+CLE.map(k=>`<button data-k="${k}" class="${k===cl?'on':''}">${CLASSES[k].nom}</button>`).join('')+'</nav><table>'+G.map(([a,b])=>`<tr><td><kbd>${a}</kbd></td><td>${b}</td></tr>`).join('')+'</table>');for(const b of $('panCorps').querySelectorAll('.clc button'))b.addEventListener('click',()=>this.commandes(b.dataset.k))}
  reglages(){if(G_PLAN?.dep)G_PLAN.lacher();const R=G_P.reg,fin_=()=>round(R.ech*100)+' %'+(G_R.ech<R.ech-.01?', baissée à '+round(G_R.ech*100)+' % pour rester fluide':''),c=(i,n,a,b,p,f)=>`<label for="r_${i}">${n}</label><input type="range" id="r_${i}" min="${a}" max="${b}" step="${p}" value="${R[i]}"><output id="o_${i}">${i==='ech'?fin_():f(R[i])}</output>`,pc=v=>round(v*100)+' %';this.pan('<h2>Réglages</h2><div class="regl">'+c('sens','Sensibilité de la souris',.2,3,.05,v=>(+v).toFixed(2).replace('.',','))+c('vol','Volume général',0,1,.05,pc)+c('mus','Musique',0,1,.05,pc)+c('secousse','Secousses de la vue',0,1.4,.1,pc)+c('ech','Finesse de l’image',.5,1,.05,pc)+`<label for="r_inv">Inverser haut et bas</label><input type="checkbox" id="r_inv" ${R.inv?'checked':''}><span></span>${G_P.etat==='titre'?`<label for="r_sv">Sauvegarde</label><input type="text" id="r_sv" value="${G_P.exporter()}" aria-label="Texte de sauvegarde, à copier ou à coller"><button id="b_sv">Copier</button><span></span><p id="m_sv">Garde ce texte pour retrouver tes armes ailleurs. Colle-en un autre pour le charger.</p><div class="svb"><button id="b_ch" hidden>Charger cette sauvegarde</button><button id="b_av" ${G_P.avant?'':'hidden'}>Reprendre la précédente</button></div>`:''}</div>`);if(G_P.etat==='titre'){const sv=$('r_sv'),ms=$('m_sv');sv.addEventListener('focus',()=>sv.select());$('b_sv').addEventListener('click',async()=>{try{await navigator.clipboard.writeText(sv.value);ms.textContent='Copié.'}catch{sv.select();ms.textContent='Fais Ctrl + C pour copier.'}});const ch=$('b_ch'),av=$('b_av'),fini=o=>{this.habiller();if(this.vue==='base')this.onglet(this.o);ms.textContent=o?'Sauvegarde chargée : '+G_P.bilan()+'.':'Le navigateur refuse d’enregistrer. Rien n’a changé.';sv.value=G_P.exporter();ch.hidden=true;av.hidden=!G_P.avant};sv.addEventListener('input',()=>{const p=sv.value.trim()===G_P.exporter()?null:G_P.examiner(sv.value);ch.hidden=!p;ms.textContent=p?'Dans ce texte : '+G_P.bilan(p)+'. Actuellement : '+G_P.bilan()+'.':sv.value.trim()===G_P.exporter()?'C’est ta sauvegarde actuelle.':'Ce texte n’est pas une sauvegarde complète du jeu.'});ch.addEventListener('click',()=>fini(G_P.importer(sv.value)));av.addEventListener('click',()=>fini(G_P.remplacer(G_P.avant)))}
    for(const i of ['sens','vol','mus','secousse','ech'])$('r_'+i).addEventListener('input',e=>{R[i]=+e.target.value;$('o_'+i).textContent=i==='sens'?R[i].toFixed(2).replace('.',','):pc(R[i]);garder('tlc8-reglages',R);G_SON.regler(R.vol,R.mus);if(i==='ech'){G_R.ech=R.ech;G_R.taille()}});$('r_inv').addEventListener('change',e=>{R.inv=e.target.checked;garder('tlc8-reglages',R)})}
  pan(h){if(G_PLAN?.dep)G_PLAN.lacher();this.sur=1;G_SON.j('ui_ouvre');document.body.classList.add('pn');$('panCorps').innerHTML=h+'<nav><button class="fort" id="bPan">Retour</button></nav>';$('panneau').hidden=false;$('bPan').addEventListener('click',()=>this.fermerPan());$('bPan').focus()}
  fermerPan(){this.sur=0;G_SON.j('ui_ferme');document.body.classList.remove('pn');$('panneau').hidden=true}
  // Portraits des armes et des ouvrages, pris avec les vrais modeles
  // etale : un portrait toutes les deux images, pour ne rien bloquer quand on change de couleur
  vignettes(etale){try{this.itP?.return?.()}catch{}const it=this.itP=this.portraits();if(!etale){while(!it.next().done);return}const n=this.vn=(this.vn||0)+1,pas=()=>{if(n!==this.vn)return;/* Jamais pendant une mission : une image de portrait coute vingt millisecondes */if(G_P.etat!=='titre'&&!G_P.auCamp){setTimeout(pas,1000);return}let fini;try{fini=it.next().done}catch(e){console.warn('portraits',e);return}if(fini){if(this.vue==='base'&&this.o!=='soldat')this.onglet(this.o)}else setTimeout(pas,this.vig?30:3)};pas()}
  *portraits(){
    // Les lots servent a nouveau d'une seance de portraits a l'autre : ils partagent leurs tampons avec le jeu et ne peuvent pas etre rendus
    const V=this.vigN={},garde=(k,f)=>{const l=(this.pose_??={})[k]??=f();for(const m of l.ms)S.add(m);return l};const r=G_R.r,S=new T.Scene(),fa={scene:new T.Scene()},W=760,Hh=400,rt=new T.WebGLRenderTarget(W,Hh,{type:T.HalfFloatType,samples:4}),cam=new T.PerspectiveCamera(22,W/Hh,.05,100),y0=900;S.environment=G_CIEL.env.texture;S.environmentIntensity=1.1;const l1=new T.DirectionalLight(0xfff0dc,5.2),l2=new T.DirectionalLight(0x9fc4ff,3.2);l1.position.set(-3,5,4);l2.position.set(4,2,-5);S.add(l1,l2);const px=new Uint16Array(W*Hh*4),cv=document.createElement('canvas');cv.width=W;cv.height=Hh;const cx=cv.getContext('2d');try{
    for(const cl of CLE){const n=M[CLASSES[cl].corps]?.os?CLASSES[cl].corps:'rempart';yield;this.vigN=V;const lot=garde('cl_'+cl,()=>new LotActeur(S,fa,n,0,1,'heros',{ombre:false})),P=(this.posC??={})[cl]??=new Pose(n),ec=U.ombF.value,ce=U.cerne.value;U.ombF.value=0;U.cerne.value=0;P.repos();P.tourne('tete',0,.12);for(const [h,q] of [['_g',1],['_d',-1]]){P.tourne('bras1'+h,-.12,0,q*.10);P.tourne('bras2'+h,-.35)}P.calcul().ecrire();tActeurs.needsUpdate=true;lot.debut();lot.ajoute(0,y0,0,1,QI,P.ligne,5,0,0,.2,0,1,0);lot.fin();this.cliche(r,S,cam,rt,px,cx,cv,'cl_'+cl,W,Hh,new V3(-.04,1.93,0),1.0,.52,.06,3.0,y0);if(cl==='v')this.cliche(r,S,cam,rt,px,cx,cv,'noyau',W,Hh,new V3(0,1.45,-.1),.98,PI-.55,.14,3.0,y0);for(const q of lot.ms)S.remove(q);U.ombF.value=ec;U.cerne.value=ce;r.setRenderTarget(null);r.setClearColor(0,1)}
    for(const [k,n] of [...FAMS.filter(k=>k!=='noyau').map(k=>[k,M[VIGM[k]]?VIGM[k]:modA(k)]),...Object.entries(DEFENSES).map(([k,d])=>[k,d.n||{robot:'robot',eclaireur:M.eclaireur?'eclaireur':'robot',mur:'mur_meurtriere'}[k]||k])]){const m=M[n];if(!m)continue;yield;this.vigN=V;const ec=U.ombF.value;U.ombF.value=0;const tour=DEFENSES[k]?.bat?G_FORT.plan(k):null;if(tour){const L={};for(const [q] of tour)L[q]??=garde('b_'+q,()=>new LotPiece(S,fa,q,1,40,{ombre:false}));for(const q in L)L[q].debut();for(const [q,x,y,z,a] of tour){QA.setFromAxisAngle(HAUT,a);L[q].ajoute(x,y0+y,z,1,QA.x,QA.y,QA.z,QA.w)}for(const q in L)L[q].fin();this.cliche(r,S,cam,rt,px,cx,cv,k,W,Hh,new V3(0,TAILLES[k][1]*.5,0),hypot(...TAILLES[k])/2,-.62,k==='plancher'?.42:.22,3.15,y0);for(const q in L)for(const u of L[q].ms)S.remove(u);U.ombF.value=ec;r.setRenderTarget(null);r.setClearColor(0,1);continue}const lot=garde(k,()=>m.os&&n!=='mine'?new LotActeur(S,fa,n,0,1,n.startsWith('arme_')?'arme':'tour',{ombre:false}):new LotPiece(S,fa,n,0,1,{ombre:false})),b=new T.Box3();const po=m.lods[0].a.position;for(let i=0;i<po.count;i+=3)b.expandByPoint(T1.set(po.getX(i),po.getY(i),po.getZ(i)));const c=b.getCenter(new V3()),t=b.getSize(new V3()),R=t.length()/2;lot.debut();if(m.os&&n!=='mine'){const P=((this.posC??={})['m_'+k]??=new Pose(n));P.repos().calcul().ecrire();tActeurs.needsUpdate=true;lot.ajoute(0,y0,0,1,QI,P.ligne,1,.0,FAM[k]?.8:0,.6,1.4,2.2)}else lot.ajoute(0,y0,0,1,0,0,0,1);lot.fin();
      const ar=n.startsWith('arme_'),an=ar?-1.22:-.62;this.cliche(r,S,cam,rt,px,cx,cv,k,W,Hh,c,R,an,ar?.12:.22,ar?3.25:DEFENSES[k]?.allie?3.3:n==='mine'?3.4:3.1,y0);for(const q of lot.ms)S.remove(q);U.ombF.value=ec;r.setRenderTarget(null);r.setClearColor(0,1)}
    }finally{rt.dispose()}const de=p=>`data:image/svg+xml,${encodeURIComponent(`<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 190 100'>${p}</svg>`)}`;V.butte=de("<path d='M14 78 62 34h66l48 44z' fill='#b98a5c'/><path d='M62 34h66l12 11H50z' fill='#dcb685'/><path d='M128 34l48 44h-40L112 45z' fill='#7d5839'/><path d='M4 78h182v5H4z' fill='#5d432d'/>");V.fosse=de("<path d='M4 40h52l20 34h42l20-34h48v44H4z' fill='#8a6442'/><path d='M4 40h52l5 8H4zM133 48l5-8h48v8z' fill='#dcb685'/><path d='M56 40l20 34h42l20-34-8 0-18 26H82L64 40z' fill='#4d3726'/>");this.vig=V;
  }
  cliche(r,S,cam,rt,px,cx,cv,k,W,Hh,c,R,an,ha,q0,y0){const di=R*q0;cam.position.set(c.x+sin(an)*di,y0+c.y+di*ha,c.z+cos(an)*di);cam.lookAt(c.x,y0+c.y,c.z);cam.updateMatrixWorld();r.setRenderTarget(rt);r.setClearColor(0,0);r.clear(true,true,false);r.render(S,cam);r.readRenderTargetPixels(rt,0,0,W,Hh,px);const I=cx.createImageData(W,Hh),f=T.DataUtils.fromHalfFloat;for(let y=0;y<Hh;y++)for(let x=0;x<W;x++){const s=((Hh-1-y)*W+x)*4,d=(y*W+x)*4,a=f(px[s+3]);for(let q=0;q<3;q++){let v=max(0,f(px[s+q]))*.62;v=(v*(2.51*v+.03))/(v*(2.43*v+.59)+.14);I.data[d+q]=255*pow(lim(v,0,1),1/2.2)}I.data[d+3]=255*lim(a,0,1)}cx.putImageData(I,0,0);this.vigN[k]=cv.toDataURL('image/webp',.86)}
  // ---------- Messages
  mot(i,t,d,b=i){$(i).textContent=t;$(b).style.opacity=1;clearTimeout(this.tm[i]);this.tm[i]=setTimeout(()=>$(b).style.opacity=0,d*1000)}
  murmure(t){const d=2.4+t.length*.055;this.fr=performance.now()/1000+d;this.htm2('qui',$('radioB').firstElementChild,'Un Baudet, tout bas');this.mot('radio',t,d,'radioB')}
  dire(t,d=2){noter(t);this.mot('dit',t,d)}
  // Un nom de voix.json : le texte s'affiche, la voix le dit
  radio(t,d=4){if(!Object.hasOwn(VOIX,t)&&/^[a-z0-9_]+$/.test(t))return;const N=this.dits_??={};N[t]=(N[t]||0)+1;if(N[t]>3&&!/^(camp_|reine|mort|m\d)/.test(t))return;const v=Object.hasOwn(VOIX,t)?VOIX[t].replace(/'/g,'’'):null;if(v)d=1.8+v.length*.062;this.htm2('qui',$('radioB').firstElementChild,v?quiDit(t):'Mado');this.fr=performance.now()/1000+d;this.mot('radio',v||t,d,'radioB');G_SON?.parler(v?t:null)}
  // Un vendeur parle quand on l'aborde : ce qui vient d'arriver d'abord, puis une de ses phrases, jamais deux fois de suite la meme
  parole(o,force){const P=G_P,n=P.avancee(),V=this.par_??={},p={armes:'cal',batir:'equ'}[o];if(!p||P.atelier)return;const t=performance.now()/1000;let L;if(force)L=[force];else{const neuf=o==='armes'?CLE.some(k=>P.suite(k)?.etat==='libre'&&P.armureLa(k))||P.prof.neufA:Object.values(DEFENSES).some(D=>!D.vieux&&D.des===n&&n>0);if(neuf&&!V[p+n]){V[p+n]=1;L=[p+'_neuf']}else{if(t-(V.t||0)<25)return;L=o==='armes'?['cal_1','cal_2','cal_3','cal_4','cal_5','cal_nid','cal_6'].slice(n?1:0,n>7?7:n>2?6:n?5:1):['equ_1','equ_2','equ_3','equ_4','equ_5','equ_nid','equ_6'].slice(0,n>4?7:n>2?6:n?4:2);if(n&&P.camp.base.some(o=>o.m)&&o==='batir')L=['equ_tombe','equ_5']}}const id=L.filter(k=>k!==V.d)[floor(random()*L.filter(k=>k!==V.d).length)]||L[0];V.d=id;V.t=t;this.dirV(id)}
  comptoir(){const V=this.par_??={},L=['com_1','com_2','com_4','com_5','com_6',...(G_P.g>3?['com_3']:[])].filter(k=>k!==V.dc),id=G_P.prof.parties<3&&!V.dc?'com_1':choix(L);V.dc=id;this.dirV(id)}
  // Dans un menu, la phrase s'ecrit en bas ; dehors, comme a la radio
  dirV(id){if(!Object.hasOwn(VOIX,id))return;if(this.vue==='base'){const e=$('parole');e.firstElementChild.textContent=quiDit(id);e.lastElementChild.textContent=VOIX[id].replace(/'/g,'’');e.style.opacity=1;clearTimeout(this.tm.pv);this.tm.pv=setTimeout(()=>e.style.opacity=0,2600+VOIX[id].length*62);G_SON?.parler(id)}else this.radio(id)}
  // Une alerte ne coupe jamais une phrase en cours, et ne se repete pas avant un moment
  alerte(id){const t=performance.now()/1000,C=this.al??={};if(G_P?.etat!=='jeu'||G_P.phase==='camp'||t<(this.fr||0)+4||C[id]!==undefined||!Object.hasOwn(VOIX,id))return;C[id]=t;this.radio(id)}
  direction(a){this.L.push({a,t:1})}touche(k){this.tou=1;if(k){this.tue=1;G_SON?.j('marque_tue',.5)}else G_SON?.j('marque_touche',.35)}
  titreBataille(t,s){noter(t+' : '+s);const a=$('annonce');a.children[0].textContent=t;a.children[2].textContent=s;a.style.opacity=1;clearTimeout(this.tm.an);this.tm.an=setTimeout(()=>a.style.opacity=0,4400)}
  geant(g){this.g=g;this.gt=3}
  // Un groupe vient de sortir de terre : son cap reste affiche quelques secondes
  venue(x,z){this.ven.push({x,z,t:9})}
  baudet(){this.bauV=-1}
  // ---------- Le registre des prises : un baton par bete, un par cinq en travers. Au bout de deux secondes, ou quand la serie s'arrete, ils se fondent dans le total
  prise(e){if(G_P.atelier)return;const t=performance.now()/1000;if(this.mk.length>=240)this.mk.shift();this.mk.push({t,g:e===1?2:1,w:POIDS[e]||1});this.mkT=t;if(this.mk.length%5===1&&SONS.ui_prise)G_SON?.j('ui_prise',.25)}
  materiaux(v,gros){const m=$('matP'),t=performance.now();this.maS=(t-(this.maT||0)<1400?this.maS||0:0)+v;this.maT=t;m.textContent='+'+nb(max(1,this.maS));m.animate([{opacity:0,transform:'translateX(.8rem)'},{opacity:1,transform:'none',offset:.12},{opacity:1,offset:.78},{opacity:0}],{duration:gros?3200:1900,easing:'ease-out'})}
  contrat(a){const p=$('promis');p.classList.remove('vu');p.querySelector('img').src=this.vig?.[a.f]||'';p.querySelector('b').textContent=a.nom;void p.offsetWidth;p.classList.add('vu');G_SON?.j(SONS.contrat?'contrat':'ui_achat',.8);if(!this.cDit){this.cDit=1;this.alerte('contrat',1)}}
  registre(dt){
    const P=G_P,q=this.tc_,t=performance.now()/1000,W=320,Hh=30,fini=t-(this.mkT||0)>1.25,K=this.mk;while(K.length&&t-K[0].t>2.4)K.shift();let at=0;for(const k of K)at+=k.w;const but=max(0,P.total-(fini?0:at));this.prA+=(but-this.prA)*vers(6,dt);if(abs(but-this.prA)<.5)this.prA=but;this.txt('prises',nb(this.prA));this.maA+=(P.mat-this.maA)*vers(5,dt);if(abs(P.mat-this.maA)<.5)this.maA=P.mat;this.txt('mat',P.atelier?'':nb(this.maA));
    if(!K.length){if(this.mkV){this.mkV=0;q.clearRect(0,0,W,Hh)}return}this.mkV=1;const s=fini?lim((t-this.mkT-1.25)/.5,0,1):0;q.clearRect(0,0,W,Hh);q.lineCap='round';const n=K.length,pas=lim((W-8)/(n+n/5),1.3,6.4),gr=n>5*46;let x=W-4+s*26;
    for(let i=n-1;i>=0;i--){const k=K[i],a=min(1,(t-k.t)/.13),h=(k.g>1?25:19)*(1-(1-a)**3);q.globalAlpha=(1-s)*(.55+.45*max(0,1-(t-k.t)/1.2))*lim((2.4-(t-k.t))*3,0,1);q.strokeStyle='rgba(17,15,12,.55)';q.lineWidth=k.g>1?3.6:2.8;if(i%5===4&&!gr){const x0=x-pas*.2,x1=x-pas*4.6;q.beginPath();q.moveTo(x1,4+(19-h));q.lineTo(x0,Hh-6);q.stroke();q.strokeStyle='#ebe4d6';q.lineWidth=1.35;q.stroke();x-=pas*.35;continue}q.beginPath();q.moveTo(x,Hh-4);q.lineTo(x,Hh-4-h);q.stroke();q.strokeStyle='#ebe4d6';q.lineWidth=k.g>1?2.2:1.35;q.stroke();x-=pas*(i%5===0?1.7:1);if(x<2)break}q.globalAlpha=1;if(s>=1)K.length=0}
  // ---------- Le cap : ou l'on regarde, et ce qui vient
  boussole(){const q=this.cc,W=720,J=G_J,ch=75*PI/180,X=a=>W/2+angle(a)/ch*(W/2),lac=atan2(sin(J.lacet),-cos(J.lacet));q.clearRect(0,0,W,44);const f=x=>lim(1.15-abs(x-W/2)/(W/2)*1.1,0,1);q.textAlign='center';q.font='600 16px Barlow';
    for(let d=0;d<360;d+=15){const x=X(d*PI/180-lac);if(x<0||x>W)continue;const c=d%45===0;q.globalAlpha=f(x)*(c?.95:.45);q.fillStyle='rgba(17,15,12,.5)';q.fillRect(x-1.5,c?22:26,3,c?9:5);q.fillStyle='#ebe4d6';q.fillRect(x-.6,c?22:26,1.2,c?9:5);if(c){const t=['N','NE','E','SE','S','SO','O','NO'][d/45];q.shadowColor='rgba(0,0,0,.8)';q.shadowBlur=4;q.fillText(t,x,17);q.shadowBlur=0}}
    q.globalAlpha=1;q.fillStyle='#ebe4d6';q.beginPath();q.moveTo(W/2,33);q.lineTo(W/2-4.5,40);q.lineTo(W/2+4.5,40);q.fill();
    // La masse, par secteur : un trait rouge d'autant plus epais qu'elles sont nombreuses
    const A=this.sect;if(A)for(let k=0;k<24;k++){if(A[k]<2)continue;const a=(k+.5)/24*TAU,x=X(a-lac);if(x<-20||x>W+20)continue;const w=W/2/5*.9;q.globalAlpha=f(lim(x,0,W))*lim(.45+A[k]/500,0,.95);q.fillStyle='#d0503c';const h=lim(1.6+A[k]*.006,1.6,6);q.fillRect(x-w/2,33,w,h)}
    // Les groupes qui viennent de sortir de terre
    q.font='600 14px Barlow';for(const v of this.ven){const a=atan2(v.x-J.p.x,-(v.z-J.p.z)),x0=X(a-lac),x=lim(x0,14,W-14),d=round(hypot(v.x-J.p.x,v.z-J.p.z)/10)*10;q.globalAlpha=min(1,v.t*.8)*(x===x0?1:.85);q.fillStyle='#f0765f';q.beginPath();if(x===x0){q.moveTo(x-6,24);q.lineTo(x+6,24);q.lineTo(x,32)}else{const s=x0<x?-1:1;q.moveTo(x-s*5,22);q.lineTo(x-s*5,34);q.lineTo(x+s*5,28)}q.fill()}
    // Le camp, quand on s'en eloigne
    if(hypot(J.p.x,J.p.z)>32){const x=lim(X(atan2(-J.p.x,J.p.z)-lac),10,W-10);q.globalAlpha=.95;q.fillStyle='#8fb6bb';q.fillRect(x-4,34,8,8)}q.globalAlpha=1}
  // ---------- Le camp vu de haut. Pres du puits, a l'echelle ; plus loin, l'echelle se resserre pour garder les cent cinquante metres en vue
  rr(d){return d<58?d*1.42:82.400+(d-58)*.36}
  xy(x,z){const d=hypot(x,z);if(d<.01)return [136,136];const r=min(131,this.rr(d))/d;return [136+x*r,136+z*r]}
  fond(){const q=this.mf.getContext('2d');q.setTransform(2,0,0,2,0,0);q.clearRect(0,0,272,272);const g=q.createRadialGradient(136,136,60,136,136,134);g.addColorStop(0,'rgba(17,15,12,.58)');g.addColorStop(1,'rgba(17,15,12,.30)');q.fillStyle=g;q.beginPath();q.arc(136,136,133,0,TAU);q.fill();q.strokeStyle='rgba(235,228,214,.30)';q.lineWidth=1;q.stroke();q.strokeStyle='rgba(235,228,214,.12)';for(const d of [58,130]){q.beginPath();q.arc(136,136,this.rr(d),0,TAU);q.stroke()}q.fillStyle='rgba(235,228,214,.85)';q.font='600 12px Barlow';q.textAlign='center';q.fillText('N',136,15);
    for(const w of G_FORT.E){if(!w.vif||w.nom.startsWith('puits_derrick'))continue;const d=hypot(w.x,w.z);if(d>58)continue;const [x,y]=this.xy(w.x,w.z),k=w.vif/w.n,e=1.42;q.save();q.translate(x,y);q.rotate(-w.a);q.fillStyle=w.coeur?k>.7?'#8fb6bb':k>.45?'#c9a86a':'#d0503c':w.camp?'rgba(143,182,187,.45)':w.nom==='plancher'?'rgba(235,228,214,.30)':k>.6?'#d9d0bf':'#8d7a66';const l=max(2,w.l*e),p=max(1.6,w.p*e);q.fillRect(-l/2,-p/2,l,p);q.restore()}}
  carte(dt){
    this.mt-=dt;this.ft-=dt;for(const v of this.ven)v.t-=dt;this.ven=this.ven.filter(v=>v.t>0);if(this.mt>0)return;this.mt=.1;const q=this.mc;if(this.ft<=0){this.ft=.9;this.fond()}q.clearRect(0,0,272,272);q.drawImage(this.mf,0,0,272,272);const J=G_J,E=G_ESSAIM,A=this.sect??=new Float32Array(24);A.fill(0);
    const Q=G_MAREE;for(let i=0;i<Q.n;i+=5)if(Q.Z[i]>-9000&&Q.B[i*4+3]>.5&&!Q.Re[i])A[floor((atan2(Q.X[i],-Q.Z[i])/TAU+1)*24)%24]+=5;
    for(let i=0;i<E.n;i++){if(fEt[i]!==1&&fEt[i]!==2)continue;const d=hypot(fX[i],fZ[i]);if(d>60)A[floor((atan2(fX[i],-fZ[i])/TAU+1)*24)%24]+=1.5;if(d>190)continue;const [x,y]=this.xy(fX[i],fZ[i]),g=fEsp[i]===1?3.6:fEsp[i]===2?2.8:2;q.fillStyle=fEsp[i]===2?'#c8d052':'#ee6f55';q.fillRect(x-g/2,y-g/2,g,g)}
    for(let k=0;k<24;k++){if(A[k]<3)continue;const a=(k+.5)/24*TAU-PI/2;q.strokeStyle=`rgba(224,94,70,${lim(.35+A[k]/500,0,.95).toFixed(2)})`;q.lineWidth=lim(2+A[k]*.008,2,7);q.beginPath();q.arc(136,136,129,a-.12,a+.12);q.stroke()}
    q.fillStyle='#ebe4d6';for(const t of G_TOURS.L)if(t.pv>0){const [x,y]=this.xy(t.x,t.z);q.beginPath();q.moveTo(x,y-3.6);q.lineTo(x+3.2,y+2.6);q.lineTo(x-3.2,y+2.6);q.fill()}for(const r of G_ROBOTS.L)if(r.a&&r.pv>0){const [x,y]=this.xy(r.p.x,r.p.z);q.beginPath();q.arc(x,y,r.ty==='robot'?4:3,0,TAU);q.fill()}
    for(const b of G_BAUDETS.L)if(b.a){const [x,y]=this.xy(b.p.x,b.p.z);q.fillStyle=b.pv<=0?'#d0503c':b.peur>0?'#e6b36a':'#bfe0e4';q.beginPath();q.arc(x,y,2.3,0,TAU);q.fill()}
    for(const c of G_COLOSSES.L)if(c.vif&&!c.fige){const [x,y]=this.xy(c.p.x,c.p.z);q.strokeStyle='#ee6f55';q.lineWidth=2;q.beginPath();q.arc(x,y,5,0,TAU);q.stroke()}
    const [x,y]=this.xy(J.p.x,J.p.z);q.save();q.translate(x,y);q.rotate(atan2(sin(J.lacet),-cos(J.lacet)));const g=q.createLinearGradient(0,0,0,-46);g.addColorStop(0,'rgba(235,228,214,.30)');g.addColorStop(1,'rgba(235,228,214,0)');q.fillStyle=g;q.beginPath();q.moveTo(0,0);q.lineTo(-30,-46);q.lineTo(30,-46);q.fill();q.fillStyle=COULS[G_P.prof.soldat.coul][1];q.strokeStyle='#110f0c';q.lineWidth=2;q.beginPath();q.moveTo(0,-7.5);q.lineTo(5.200,5.500);q.lineTo(0,2.800);q.lineTo(-5.200,5.500);q.closePath();q.stroke();q.fill();q.restore();
    // Les Baudets : un oeil par robot
    const S=G_BAUDETS.L.map(b=>!b.a?'x':b.pv<=0?'t':b.peur>0?'p':'o').join('');if(this.bauV!==S){this.bauV=S;[...$('bau').children].forEach((e,i)=>{e.style.display=S[i]==='x'?'none':'';e.setAttribute('class',S[i]==='t'?'terre':S[i]==='p'?'peur':'')})}
  }
  moyen(i,v,cl,n){const e=this.mo[i],V=this.V,k='mo'+i;const t=v.toFixed(2);if(V[k]!==t){V[k]=t;e.style.setProperty('--v',t)}if(V[k+'c']!==cl){V[k+'c']=cl;const h=e.classList.contains('cachee');e.className=cl;if(h)e.classList.add('cachee')}if(V[k+'n']!==n){V[k+'n']=n;e.children[2].textContent=n}}
  // ---------- Chaque image
  maj(dt){
    const P=G_P,J=G_J,A=G_ARMES,a=A.a;if(P.etat==='titre'||!a||!this.br)return;if((P.etat==='mort'&&P.tm>.8))$('hud').classList.add('cache');const S=a.s,v=P.phase==='vague',C=G_CERVEAU,F=G_FORAGE;this.carte(dt);this.boussole();this.registre(dt);
    // Le forage : la profondeur descend sous les yeux
    this.txt('prof','−'+virg(F.prof)+' m');$('forage').children[1].firstElementChild.style.transform=`scaleX(${(v?F.p:1).toFixed(4)})`;const lent=v&&P.B.ty!=='sortie'&&F.actif&&F.p<1&&!G_BAUDETS.auMoteur&&F.t>4;if(this.V.le!==lent){this.V.le=lent;$('forage').classList.toggle('lent',lent)}this.txt('forT',P.phase==='camp'?'Foreuse à l’arrêt':P.phase==='choix'?'Mission tenue':P.phase==='eau'?'L’eau':P.gagne?'La reine est morte':lent?'Au ralenti, personne au moteur':'sur '+round(F.d1||0)+' m, '+F.couche);
    const w=G_ESSAIM.viv,ma=G_MAREE.viv-G_MAREE.res;this.txt('vagueT',P.phase==='camp'?'':v&&!P.gagne&&P.B.ty==='sortie'?(C.oeufs?C.oeufs+(C.oeufs>1?' pontes. ':' ponte. ')+'Éclosion dans '+max(0,ceil(min(...C.nids.filter(n=>!n.mort).map(n=>n.tE-n.t))))+' s.  ':'')+(w?'Objectif : '+(P.B.laisser?'nettoyer sans réveiller le colosse':'tout éliminer')+'. Il en reste '+nb(w):''):v&&!P.gagne?'Objectif : défendre la foreuse.  '+(C.nA>1?'Vague '+C.assautN+' sur '+C.nA+'.  ':'')+(w+ma?nb(w)+(w>1?' proches':' proche')+(ma?', '+nb(ma)+' en marche':''):''):'');
    {const u=P.atelier?lim(((P.coeur??1)-SEUIL)/(1-SEUIL),0,1):lim(((P.coeur??1)-P.seuilB)/(1-P.seuilB),0,1),c=u.toFixed(2);if(this.V.ba!==c){this.V.ba=c;$('car').querySelector('u').style.transform=`scaleX(${c})`;$('carP').textContent=round(u*100)+' %';$('car').classList.toggle('mal',u<.5)}}
    // Le contrat : la prochaine arme, et ce qu'il manque
    {const s=P.suivante,pm=P.promises;this.sty('conL','visibility',P.atelier?'hidden':'');this.sty('prL','visibility',P.atelier?'hidden':'');this.sty('matL','visibility',P.atelier?'hidden':'');if(s){const PC=PRISES_CL[P.cl],p0=PC[PC.indexOf(s)-1]?.pr||0;this.htm('conT',`<b>${s.nom}</b> à ${nb(s.pr)}${pm.length?'. '+(pm.length>1?pm.length+' armes promises':PAR_ID[pm[pm.length-1].id].nom+' promise'):''}`);$('conL').lastElementChild.firstElementChild.style.transform=`scaleX(${lim((P.total-p0)/(s.pr-p0),0,1).toFixed(3)})`}else this.txt('conT','')}
    const co=J.vie<1.05?'var(--rouge)':J.vie<2.05?'#e6b36a':'var(--os)';this.sty('vie','cssText','--c:'+co);const I=$('vie').children;for(let i=0;i<J.vieM;i++){const w=lim(J.vie-i,0,1).toFixed(2);if(this.V['v'+i]!==w){this.V['v'+i]=w;I[i].style.setProperty('--v',w)}}
    const on=J.ondeT<=0,fo=A.foudre?1:A.charge,cl=J.cl,mo=(i,k)=>{if(k==='onde')this.moyen(i,on?1:1-J.ondeT/J.K.onde,on?'ok':'','');else if(k==='foudre')this.moyen(i,fo,fo>=1?'plein':'','');else if(k==='bond')this.moyen(i,J.bonds/max(1,J.K.bonds),J.bonds?'ok':'','');else if(k==='grenade')this.moyen(i,A.grenades>=J.K.grenades?1:(A.grT||0)/GRENADE_T,A.grenades?'ok':'',A.grenades||'');else if(k==='marcheur'){const r=J.pilote||G_ROBOTS.L.find(r=>r.a&&r.sien&&r.pv>0);this.moyen(i,r?r.pv/r.pvM:0,r?J.pilote?'plein':'ok':'','')}else if(cl==='v')this.moyen(i,k==='elan'?1-J.elanC/.34:J.en/J.enM,J.panne?'':'ok','');else{const n=k==='elan'?J.pouC:J.pouH,N=J.pou(k==='elan'?'cote':'haut');this.moyen(i,N?n/N:0,n?'ok':'',N?n:'')}};this.mo.forEach((e,i)=>mo(i,e.dataset.k));
    this.jauge(J,A);this.armes(J,A,P);
    if(A.serie>=200)this.alerte('carnage',240);if(J.vie<1.05&&!J.mort&&!J.saisi)this.alerte('vie_basse',40);if(J.saisi)this.alerte('saisi',30);
    this.gt-=dt;const g=GEANTS[1].vif?GEANTS[1]:this.gt>0&&this.g?.vif?this.g:GEANTS[0].vif&&GEANTS[0].et==='ouvert'?GEANTS[0]:null;if(g?.colosse&&!g.vif)this.gt=0;this.sty('geant','opacity',g?'1':'0');if(g){$('geant').firstElementChild.textContent=g.nom;$('geant').querySelector('u').style.transform=`scaleX(${max(0,g.pv/g.pvm).toFixed(3)})`}
    this.objectif(P,J);
    // Remonter ou forer encore
    const cx=P.phase==='choix'&&P.etat==='jeu'&&!P.gagne,re_=cx&&P.choixT>9;this.sty('choix','opacity',cx?'1':'0');if(this.V.re_!==re_){this.V.re_=re_;$('hud').classList.toggle('reste',re_)}if(this.V.cx!==cx){this.V.cx=cx;$('hud').classList.toggle('choisit',cx);if(cx)$('choix').querySelector('.kE').textContent=tch('KeyE')}if(cx){const c=$('choix'),re=P.encore<ENCORE_MAX;this.htm2('cxT',c.children[0],'Mission tenue');this.htm2('cxP',c.children[1],'Maintiens '+tch('KeyE')+' pour rentrer au camp. Rien ne presse.');c.children[2].children[1].style.visibility=re&&(!sortie(P.g)||P.atelier)?'':'hidden';this.htm2('cx1',c.children[2].children[0].lastElementChild,nb(P.pr)+' prises et '+nb(P.matG)+' matériaux, et '+nb((P.enSoute||0)+(P.ravit?0:P.solde()))+' à vendre au vaisseau.');this.htm2('cx2',c.children[2].children[1].lastElementChild,'Une armée de plus. Ton arme principale gagne au moins une étoile. Si tu tombes, tu perds la moitié de tout.')}
    // Aide selon la situation : d'abord celle de la classe, tant qu'on la decouvre
    let h='';const du=P.duree,pr_=P.phase==='camp'?P.pres:null,ep_=P.phase!=='camp'?G_EPAVES.pres:null;$('hud').classList.toggle('auCamp',P.phase==='camp');if(P.phase==='camp')h=pr_?pr_.k==='foreuse'?`Maintiens <kbd>${tch('KeyE')}</kbd> : démarrer la foreuse et lancer la mission ${P.atelier?'':P.g+1}`:pr_.k==='monter'?`Maintiens <kbd>${tch('KeyE')}</kbd> : monter ${ETATS[P.camp.etat+1].nom.replace(/^L/,'l')}. Gratuit`:pr_.k==='epave'?`Maintiens <kbd>${tch('KeyE')}</kbd> : fouiller l’épave`:pr_.k==='armure'?`<kbd>${tch('KeyE')}</kbd> enfiler l’armure du ${pr_.nom}`.replace('du Crécerelle','de la Crécerelle'):pr_.k==='vente'?`<kbd>${tch('KeyE')}</kbd> vendre la cargaison, +${nb(P.camp.soute)} matériaux`:`<kbd>${tch('KeyE')}</kbd> parler. ${pr_.nom}`:C.dMin<34?'<b>Elles t’observent.</b> Un coup de feu, ou un pas de trop, et la mission commence':'';if(ep_)h=`Maintiens <kbd>${tch('KeyE')}</kbd> : fouiller l’épave`;else if(re_)h=`Mission tenue. Maintiens <kbd>${tch('KeyE')}</kbd> : rentrer au camp`+(P.encore<ENCORE_MAX&&(!sortie(P.g)||P.atelier)?'. <kbd>Entrée</kbd> : encore une vague':'');this.sty('tenir','opacity',P.tE>.02&&P.etat==='jeu'?'1':'0');$('tenir').firstElementChild.style.transform=`scaleX(${lim(P.tE||0,0,1).toFixed(3)})`;if(v&&!P.encore&&cl!=='c'&&P.prof.prises[cl]<900&&P.duree<42){const K=J.K,vo=K.plane?'<kbd>Espace</kbd> : un grand saut. Garde-le appuyé pour planer':K.rg<2?'<kbd>Espace</kbd> maintenu : voler, un court instant':'<kbd>Espace</kbd> maintenu : voler. <kbd>Maj</kbd> : élan',pr=K.cote?'<kbd>Maj</kbd> : les propulseurs du pieu te lancent où tu vas':'Aucun propulseur pour l’instant : laisse-les venir à toi';const c={v:[[4,10,vo],[12,19,'Maintiens le <kbd>Clic gauche</kbd> pour charger la lance, relâche pour frapper'],[22,29,'Voler et tirer vident la même jauge. À zéro, c’est la panne'],[33,39,'<kbd>2</kbd> le rayon, pour ce qui est loin']],f:[[4,11,'<kbd>Clic gauche</kbd> bras gauche, <kbd>Clic droit</kbd> bras droit'],[13,20,pr],[23,29,'<kbd>2</kbd> ou molette : l’autre paire, et le bouclier'],[32,39,'Bouclier levé au dernier moment : il renvoie le coup']],a:[[4,11,'<kbd>Clic gauche</kbd> colle une bombe, <kbd>Clic droit</kbd> les fait sauter'],[13,20,A.slots.slice(1,3).map((s,i)=>`<kbd>${i+2}</kbd> ${s.s.nom}`).join(', ')],[23,30,'Chaque mort, d’où qu’elle vienne, paie tes prochains appels']]}[cl].find(q=>du>q[0]&&du<q[1]);if(c)h=c[2]}if(cl==='a'&&!h&&!J.pilote&&v&&G_ROBOTS.L.some(r=>r.a&&r.sien&&r.pv>0&&!(r.ciel>0)&&hypot(r.p.x-J.p.x,r.p.z-J.p.z)<7))h=`<kbd>${tch('KeyE')}</kbd> monter dans le marcheur`;if(!h&&v&&!P.encore&&P.g<5&&!P.deja){const T=tch('KeyT'),c=[[[cl==='c'?5:99,11,'<kbd>Clic droit</kbd> viser, <kbd>Clic gauche</kbd> tirer. Insiste : la carapace cède'],[14,20,'<kbd>Maj</kbd> courir. Garde tes distances : elle mord, toi tu tires']],[[3,10,'Elles t’observent tant que tu restes loin. Un groupe à la fois'],[16,23,'Recule en tirant. À trois contre un, tu perds']],[[5,12,`Elles arrivent par le nord. <kbd>${T}</kbd> construire, le combat t’attend. Une butte, un fossé`],[38,44,'Les soldates sont blindées de face. Vise l’arrière, ou les pattes']],[[4,10,'Les soldates sont blindées de face. Passe derrière']],[[4,12,'Le colosse dort. Ne le touche pas, ne t’approche pas : tu n’es pas de taille'],[18,25,'Attire-les loin de lui avant de tirer']]][P.g]?.find(q=>du>q[0]&&du<q[1]);if(c)h=c[2]}if(J.pied_&&!h&&(cl==='c'||cl==='a')&&!J.pilote)h='<kbd>Espace</kbd> monter là-haut';if(sansPrise>.5)h=refus>4?'<b>Le navigateur ne donne pas la souris au jeu.</b> Clique encore dans l’image, ou <kbd>Échap</kbd> pour le menu':'<b>Clique dans l’image pour prendre les commandes</b>';this.htm('aide',h);this.sty('aide','opacity',h&&P.etat==='jeu'?'1':'0');
    // Saisie
    const s=J.saisi;this.sty('pris','opacity',s?'1':'0');if(s)$('prisC').style.strokeDasharray=lim(max(s.po,1-s.pv/100)*100,0,100)+' 100';
    this.reperes(P,J);const lu=J.lunette||0;this.sty('lunette','opacity',lu>.05?lu.toFixed(2):'0');if(lu>.3)this.htm2('lun',$('lunette').lastElementChild,J.portee>1490?'':round(J.portee)+' m');
    this.viser(dt,a,S,J);
  }
  // Au camp : quelle mission, et quoi faire maintenant. Une seule chose obligatoire, le reste si l'on veut
  objectif(P,J){if(P.phase!=='camp')return;const B=P.B,e=$('but').children,ou=B=>{const q=CAPS_N[B.ty==='assaut'?round(VOIES[B.fr[0]].cap/45)%8:[...capsB(B)][0]]||'ouest';return (/^[aeo]/.test(q)?'à l’':'au ')+q},re=G_EPAVES.reste,d=hypot(J.p.x,J.p.z),L=[];
    this.htm2('but0',e[0],P.atelier?'Défi':'Mission '+(P.g+1)+' sur '+NG+(P.faite(P.d,P.g)?', déjà faite':''));this.htm2('but1',e[1],B.nom);this.htm2('but2',e[2],P.atelier?'Sur ta base, avec tes règles.':(B.ty==='assaut'?'Assaut : elles viennent, tu défends la foreuse. Regarde ':'Sortie : tu vas les chercher ')+ou(B)+'.');
    L.push('<li>'+(P.chantier?'Monte '+ETATS[P.camp.etat+1].nom.replace(/^L/,'l')+' à la foreuse':'Démarre la foreuse')+(d>13?', à '+round(d/5)*5+' m':'')+'</li>');if(P.camp.soute>0&&!P.atelier)L.push('<li class="opt">Vends la cargaison au vaisseau, +'+nb(P.camp.soute)+'</li>');const T_=P.camp.base.filter(o=>o.m).length;if(T_)L.push('<li class="opt">'+(T_>1?T_+' ouvrages à relever':'Un ouvrage à relever')+' au chantier</li>');else if(P.avancee()&&P.mat>=16)L.push('<li class="opt"><kbd>'+tch('KeyT')+'</kbd> construire</li>');if(re)L.push('<li class="opt">'+(re>1?re+' épaves à fouiller':'Une épave à fouiller')+' dans les environs</li>');this.htm2('but3',e[3],L.join(''))}
  // La jauge sous l'armure : energie de la Crecerelle, bouclier du Foreur, blindage du marcheur
  jauge(J,A){const e=$('jauge');let v=null,t='',mal=false;if(J.pilote){v=J.pilote.pv/J.pilote.pvM;t='Marcheur';mal=v<.3}else if(J.cl==='v'){v=J.en/J.enM;t=J.panne?'Panne':'Énergie';mal=!!J.panne}else if(J.cl==='f'){const b=A.slots.find(s=>s.f==='bouclier'&&A.deux.includes(s));if(b){v=b.fond>0?1-b.fond/b.s.rech:b.du/b.s.dur;t=b.fond>0?'Bouclier en surchauffe':'Bouclier';mal=b.fond>0||v<.25}}const vu=v!==null;if(this.V.jaV!==vu){this.V.jaV=vu;e.hidden=!vu}if(!vu)return;const w=lim(v,0,1).toFixed(3);if(this.V.jaW!==w){this.V.jaW=w;e.querySelector('u').style.transform=`scaleX(${w})`}if(this.V.jaT!==t){this.V.jaT=t;e.firstElementChild.textContent=t}if(this.V.jaM!==mal){this.V.jaM=mal;e.classList.toggle('mal',mal)}}
  // Ce que porte chaque main : ce qu'il reste, et ou en est la recharge
  bras(i,s,J){const e=this.br[i],V=this.V,k='ar'+i,vu=!!s;if(V[k+'v']!==vu){V[k+'v']=vu;e.style.display=vu?'':'none'}if(!vu)return;const S=s.s||{},f=s.f,ap=S.appel;let m,b,n=S.nom,bas=false,fl=false;
    if(s.txt!==undefined){m=s.txt;b=s.b;n=s.nom}else if(ap){const p=s.m>0||s.lance_;m=p?'<small>Prêt</small>':S.cr?nb(max(0,S.cr-s.cr))+'<small>prises</small>':ceil(max(0,s.ct))+'<small>s</small>';b=p?1:S.cr?s.cr/S.cr:1-s.ct/(S.tps||1);fl=!p}
    else if(f==='bouclier'){m=round(100*(s.fond>0?1-s.fond/S.rech:s.du/S.dur))+'<small>%</small>';b=s.fond>0?1-s.fond/S.rech:s.du/S.dur;bas=s.fond>0||b<.25;fl=s.fond>0}
    else if(S.melee){m='';b=S.charge?s.ap>0?min(1,s.ap/S.charge):1-lim(s.c*S.cad,0,1):1-lim(s.c*S.cad,0,1)}
    else if(S.cout&&!S.acc){const q=floor(J.en/S.cout);m=J.panne?'':q+`<small>${q>1?'tirs':'tir'}</small>`;b=S.charge&&s.ap>0?min(1,s.ap/S.charge):1-lim(s.c*S.cad,0,1);bas=q<2}
    else{m=f==='flamme'||f==='bruleur'||f==='rayon'?virg(s.m/S.cad)+'<small>s</small>':s.m+`<small>${S.charg}</small>`;b=s.r>0?1-s.r/s.rT:s.m/S.charg;bas=s.r<=0&&s.m<=S.charg*.22;fl=s.r>0;if(s.r>0)n='Recharge'}
    const c=e.lastElementChild.children;if(V[k+'m']!==m){V[k+'m']=m;c[0].innerHTML=m}const w=lim(b,0,1).toFixed(3);if(V[k+'b']!==w){V[k+'b']=w;c[1].firstElementChild.style.transform=`scaleX(${w})`}if(V[k+'n']!==n){V[k+'n']=n;c[2].textContent=n}const z=(bas?'bas ':'')+(fl?'fl':'');if(V[k+'z']!==z){V[k+'z']=z;e.className='bras '+z}if(V[k+'i']!==f){V[k+'i']=f;e.firstElementChild.src=this.vig?.[f]||''}}
  armes(J,A,P){let s2='';const dx=A.paires||J.pilote?'deux':'';if(this.V.arC!==dx){this.V.arC=dx;$('arme').className=dx}if(J.pilote){const r=J.pilote;this.bras(0,{f:'rotatif',txt:'',b:r.sp,nom:'Canon'},J);this.bras(1,{f:'missiles',txt:r.cm>0?ceil(r.cm)+'<small>s</small>':'<small>Prêts</small>',b:1-r.cm/4.2,nom:'Missiles'},J);s2=`<b>${tch('KeyE')}</b> descendre`}else if(A.paires){this.bras(0,A.deux[0],J);this.bras(1,A.deux[1],J);const o=A.paires[1-A.ip].filter(Boolean);s2=o.length?`<b>${2-A.ip}</b> ${o.map(s=>s.s.nom+(s.r>0?' (recharge)':'')).join(', ')}`:''}else{this.bras(0,A.a,J);if(this.br[1])this.bras(1,null,J);s2=A.slots.map((q,i)=>i===A.i?'':`<b>${i+1}</b> ${q.s.nom}${q.s.appel?q.m>0?'':q.s.cr?', '+round(100*q.cr/q.s.cr)+' %':', '+ceil(max(0,q.ct))+' s':q.r>0?' (recharge)':''}`).filter(Boolean).join('')}this.htm('sacs',s2)}
  // Colosses au loin, Baudets a terre : un trait et une distance
  reperes(P,J){const B=$('marq'),L=[];if(P.etat==='jeu'&&!J.saisi)for(const o of G_EPAVES.L)if(G_EPAVES.pleine(o)&&hypot(o.x-J.p.x,o.z-J.p.z)<42)L.push(['epa',o.x,sol(o.x,o.z)+3.6,o.z]);if(P.phase==='camp'&&P.etat==='jeu'){for(const c of COMPTOIRS)L.push(['com',c.x,sol(c.x,c.z)+3.5,c.z,c.nom]);L.push(['com for',0,Y0+6.6,0,P.chantier?'Foreuse à agrandir':'Démarrer la mission']);if(P.camp.soute>0&&G_NAVETTE.la)L.push(['com for',QUAI[0]+9,sol(QUAI[0],QUAI[1])+9,QUAI[1]-6,'Vendre au Comptoir, +'+nb(P.camp.soute)]);for(const k of CLE)if(k!==P.cl&&P.armureLa(k)&&hypot(PORTANTS[k][0]-J.p.x,PORTANTS[k][1]-J.p.z)<16)L.push(['com',PORTANTS[k][0],sol(...PORTANTS[k])+2.9,PORTANTS[k][1],ARMURES[k].nom]);const S=G_CERVEAU.sites[0];if(S)L.push(['obj',S.x,sol(S.x,S.z)+11,S.z,'']);else if(P.B.fr){const V=VOIES[P.B.fr[0]].p[95];L.push(['obj',V[0],sol(V[0],V[1])+14,V[1],'Elles viendront par là'])}}else if(P.etat==='jeu'&&!J.saisi){if(P.phase==='vague'){for(const S of G_CERVEAU.sites)if(!S.nids.length&&!S.eveil)L.push(['obj',S.x,sol(S.x,S.z)+7,S.z,'']);for(const n of G_CERVEAU.nids)if(!n.mort)L.push(['obj',n.x,n.y+4.5,n.z,'Œufs, '+max(0,ceil(n.tE-n.t))+' s'])}for(const b of G_BAUDETS.L)if(b.a&&b.pv<=0)L.push(['bau',b.p.x,b.p.y+2.1,b.p.z]);for(const c of G_COLOSSES.L)if(c.vif&&!c.fige)L.push(['col',c.p.x,c.p.y+28.5,c.p.z]);
    // Les cibles que l'arme en main va suivre
    const A=G_ARMES,q=A.paires?A.deux.find(s=>s?.s.verrou):A.a?.s.verrou?A.a:null;if(q&&!J.pilote&&!J.mort&&!J.panne){this.vt=(this.vt||0)-dtG;if(this.vt<=0){this.vt=.12;this.vc=A.viser_(J,min(10,q.s.verrou),q.s.port,q.f==='missiles'?.6:.46).map(c=>[c[1],c[2]])}for(const [i,g] of this.vc||[])if(G_ESSAIM.vivante(i,g)){const c=G_ESSAIM.centre(i,T2);L.push(['ver',c.x,c.y+.9,c.z])}}
    for(const r of G_ROBOTS.L)if(r.a&&r.sien&&r.pv>0&&!J.pilote)L.push(['mar',r.p.x,r.p.y+8,r.p.z])}while(B.children.length<L.length){const d=document.createElement('div');d.innerHTML='<i></i><span></span>';B.appendChild(d)}
    for(let i=0;i<B.children.length;i++){const d=B.children[i],o=L[i];if(!o){d.style.display='none';continue}const p=T1.set(o[1],o[2],o[3]),D=p.distanceTo(J.p),q=p.project(G_R.cam);if(q.z>1||abs(q.x)>1.05||abs(q.y)>1.05){d.style.display='none';continue}d.style.display='';if(d.className!==o[0])d.className=o[0];d.style.opacity=o[0].startsWith('com')?lim(1.25-D/60,.35,1):o[0]==='obj'?(D<14?0:.95):o[0]==='col'?(D<70?0:.8):o[0]==='mar'?(D<9?0:.8):.9;d.style.transform=`translate(${((q.x*.5+.5)*innerWidth).toFixed(1)}px,${((-q.y*.5+.5)*innerHeight).toFixed(1)}px) translate(-50%,-100%)`;const t=o[0].startsWith('com')?D<4?'':o[4]:o[0]==='obj'?(o[4]?o[4]+', ':'')+round(D/5)*5+' m':o[0]==='ver'?'':o[0]==='epa'?'Épave':o[0]==='bau'?'À terre':round(D/5)*5+' m';if(d.t!==t){d.t=t;d.lastElementChild.textContent=t}}}
  viser(dt,a,S,J){
    const c=this.m,W=320,o=W/2;c.clearRect(0,0,W,W);this.tou=max(0,this.tou-dt*5.5);this.tue=max(0,this.tue-dt*3.2);if(J.saisi||J.mort)return;const os='#f2ecdf',kc=COULS[G_P.prof.soldat.coul][1];c.save();c.translate(o,o);if(J.lunette>.5){if(this.tou>0){const k=this.tue>0;c.globalAlpha=min(1,this.tou*1.6);c.lineWidth=2;c.strokeStyle=k?'#ee6f55':os;for(const [x,y] of [[1,1],[-1,1],[1,-1],[-1,-1]]){c.beginPath();c.moveTo(x*14,y*14);c.lineTo(x*24,y*24);c.stroke()}}c.fillStyle='#ee6f55';c.beginPath();c.arc(0,0,1.6,0,TAU);c.fill();c.restore();if(a.r>0){c.lineWidth=2;c.strokeStyle=os;c.beginPath();c.arc(o,o,46,-PI/2,-PI/2+TAU*(1-a.r/a.rT));c.stroke()}this.arcs(dt,J);return}c.lineCap='butt';const e=mix(S.disp??(J.cl==='c'?.02:.012),S.dispV??.01,J.zoom),f=innerHeight/(2*tan(G_R.cam.fov*PI/360))*(320/($('mire').clientWidth||320)),r=lim(e*f+J.kick*7+(J.vit>.3?3:0),4,120),li=(x,y,X,Y,w,col)=>{c.lineWidth=w+1.8;c.strokeStyle='rgba(0,0,0,.42)';c.beginPath();c.moveTo(x,y);c.lineTo(X,Y);c.stroke();c.lineWidth=w;c.strokeStyle=col;c.beginPath();c.moveTo(x,y);c.lineTo(X,Y);c.stroke()},co=J.vif?'#f29a86':os,al=J.sprint?.3:1;c.globalAlpha=al;
    // Les dernieres : un trait par survivante autour du viseur, pour ne jamais chercher
    if(G_P.phase==='vague'&&G_CERVEAU.tH>1.5&&G_ESSAIM.viv<=14)for(let i=0,k=0;i<G_ESSAIM.n&&k<14;i++){if(fEt[i]!==1&&fEt[i]!==2)continue;k++;const q=atan2(fX[i]-J.p.x,fZ[i]-J.p.z)-J.lacet,d=hypot(fX[i]-J.p.x,fZ[i]-J.p.z);c.save();c.rotate(-q);c.globalAlpha=al*lim(1.15-d/220,.4,.9);li(0,-122,0,-134,2.2,'#ee6f55');c.restore()}
    if(a.f==='dispersion'||a.f==='chasse'||a.f==='flamme'){for(let k=0;k<4;k++){const t=k*PI/2+PI/4;c.lineWidth=3.4;c.strokeStyle='rgba(0,0,0,.38)';c.beginPath();c.arc(0,0,r,t-.30,t+.30);c.stroke();c.lineWidth=1.5;c.strokeStyle=co;c.beginPath();c.arc(0,0,r,t-.30,t+.30);c.stroke()}}else for(const [x,y] of [[1,0],[-1,0],[0,1],[0,-1]])if(!(y<0&&J.zoom>.5))li(x*(r+3),y*(r+3),x*(r+10),y*(r+10),1.5,co);
    c.fillStyle='rgba(0,0,0,.5)';c.beginPath();c.arc(0,0,2.3,0,TAU);c.fill();c.fillStyle=co;c.beginPath();c.arc(0,0,1.3,0,TAU);c.fill();// Les deux bras du Foreur : un arc de chaque cote. L'energie de la Crecerelle : un arc a gauche
    const arc=(r,a0,a1,u,col)=>{c.lineWidth=3.8;c.strokeStyle='rgba(0,0,0,.35)';c.beginPath();c.arc(0,0,r,min(a0,a1),max(a0,a1));c.stroke();if(u<=.005)return;const x=a0+(a1-a0)*lim(u,0,1);c.lineWidth=2;c.strokeStyle=col;c.beginPath();c.arc(0,0,r,min(a0,x),max(a0,x));c.stroke()};
    if(J.cl==='v'){const u=J.en/J.enM;arc(44,PI*.72,PI*1.28,u,J.panne?'#ee6f55':u<.25?'#e6b36a':os)}else if(G_ARMES.paires&&!J.pilote)for(let k=0;k<2;k++){const s=G_ARMES.deux[k];if(!s)continue;const Z=s.s,u=s.f==='bouclier'?s.fond>0?1-s.fond/Z.rech:s.du/Z.dur:s.r>0?1-s.r/s.rT:s.ap>0&&Z.charge?s.ap/Z.charge:s.c>.08?1-s.c*Z.cad:-1;if(u>=0&&u<1)k?arc(36,PI*.28,-PI*.28,u,s.f==='bouclier'&&(s.fond>0||u<.25)?'#ee6f55':os):arc(36,PI*.72,PI*1.28,u,s.f==='bouclier'&&(s.fond>0||u<.25)?'#ee6f55':os)}
    const an=G_ARMES.paires||J.pilote?0:S.tient&&a.ap>0?a.ap/S.charge:a.f==='guide'&&a.ap>0?a.ap/S.charge:a.r>0?1-a.r/a.rT:a.f==='rail'&&a.ap>0?a.ap/S.charge:a.f==='rotatif'&&a.spin>0&&a.spin<1?a.spin:0;if(an>0){c.lineWidth=3.6;c.strokeStyle='rgba(0,0,0,.35)';c.beginPath();c.arc(0,0,30,-PI/2,-PI/2+TAU);c.stroke();c.lineWidth=1.8;c.strokeStyle=os;c.beginPath();c.arc(0,0,30,-PI/2,-PI/2+TAU*an);c.stroke()}
    // Touche : quatre traits brefs. Tue : les memes, a la couleur de l'armure, et ils restent un peu plus
    if(this.tou>0){const k=this.tue>0,d=10,l=k?9:6;c.globalAlpha=min(1,(k?this.tue:this.tou)*1.5);for(const [x,y] of [[1,1],[-1,1],[1,-1],[-1,-1]])li(x*d,y*d,x*(d+l),y*(d+l),k?2:1.5,k?kc:os)}c.restore();
    this.arcs(dt,J);
  }
  arcs(dt,J){const q=this.d;q.clearRect(0,0,560,560);for(let i=this.L.length-1;i>=0;i--){const l=this.L[i];l.t-=dt*.9;if(l.t<=0){this.L.splice(i,1);continue}const t=-PI/2-angle(l.a-J.lacet);q.globalAlpha=min(1,l.t*1.5);q.strokeStyle='rgba(0,0,0,.4)';q.lineWidth=8;q.beginPath();q.arc(280,280,228,t-.22,t+.22);q.stroke();q.strokeStyle='#e0604a';q.lineWidth=4.5;q.beginPath();q.arc(280,280,228,t-.21,t+.21);q.stroke()}q.globalAlpha=1;
  }
}

// ===== 115-rapport.js
// Le rapport de bug : une image du jeu, son etat, ce qui vient de se passer, et la phrase du joueur. Rien ne part tout seul :
// il enregistre un fichier a envoyer, copie le texte, ou ouvre un ticket GitHub deja rempli. F8 marche partout, meme en plein combat.
const VERSION='8.1',DEPOT='https://github.com/victor-hub-g/derniere-escorte/issues/new',ERREURS=[],JOURNAL=[],T0_=performance.now();
const noter=t=>{const s=floor((performance.now()-T0_)/1000);JOURNAL.push(String(floor(s/60)).padStart(2,'0')+':'+String(s%60).padStart(2,'0')+'  '+String(t).replace(/\s+/g,' ').slice(0,200));if(JOURNAL.length>60)JOURNAL.shift()};
// Un chemin de fichier local peut contenir le nom de la personne : il n'a rien a faire dans un rapport
const anonyme=t=>String(t).replace(/file:\/\/\/[^\s)]*\//g,'').replace(/[A-Za-z]:[\\/](?:[^\s\\/:]+[\\/])*/g,'');
{const er=t=>{t=anonyme(t).slice(0,500);if(ERREURS.length<12&&!ERREURS.includes(t)){ERREURS.push(t);noter('ERREUR '+t.split('\n')[0])}};addEventListener('error',e=>er(e.error?.stack||e.message));addEventListener('unhandledrejection',e=>er(e.reason?.stack||e.reason));const o=console.error;console.error=(...a)=>{er(a.map(x=>x?.stack||x).join(' '));o.apply(console,a)}}
const RAPPORT={img:null,png:null,mot:'',sig:'',
  // Chaque image : on ne note que ce qui change
  suivre(){const P=G_P;if(!P)return;const s=[P.etat,P.etat==='titre'?G_HUD?.vue+'/'+G_HUD?.o:P.phase,P.d,P.g,P.cl].join();if(s===this.sig)return;this.sig=s;noter(this.ou())},
  ou(){const P=G_P,E={titre:G_HUD?.vue==='base'?'menu du camp, '+({mission:'contrats',batir:'chantier',armes:'armurier',soldat:'peinture'}[G_HUD.o]||''):'écran titre',jeu:{camp:'au camp',vague:'en mission',choix:'mission tenue',eau:'l’eau jaillit'}[P.phase]||P.phase,plan:'construction en mission',pause:'pause',butin:'relevé',mort:'mort'}[P.etat]||P.etat;return E+', mission '+(P.g+1)+(P.atelier?' (défi)':'')+', '+CLASSES[P.cl].nom},
  carte(){try{const g=G_R.r.getContext(),x=g.getExtension('WEBGL_debug_renderer_info');return x?g.getParameter(x.UNMASKED_RENDERER_WEBGL):g.getParameter(g.RENDERER)}catch{return 'inconnue'}},
  contexte(){
    const L=[],l=(n,f)=>{let v;try{v=f()}catch(e){v='illisible'}if(v!==undefined&&v!==null&&v!=='')L.push(n+' : '+v)},P=G_P,J=G_J,t=i=>$(i)?.innerText?.replace(/\s*\n+\s*/g,' / ').trim();
    l('Version',()=>VERSION+(location.protocol==='file:'?', fichier':', en ligne'));l('Date',()=>new Date().toLocaleString('fr-FR'));if(P){
      l('Où',()=>this.ou());l('Mission',()=>P.B.nom+', '+DIF[P.d].n+(P.phase==='vague'?', depuis '+round(P.duree)+' s':''));l('Missions gagnées',()=>Object.keys(P.prof.fait).join(' ')||'aucune');
      l('Joueur',()=>'x '+J.p.x.toFixed(1)+', z '+J.p.z.toFixed(1)+', hauteur '+(J.p.y-sol(J.p.x,J.p.z)).toFixed(1)+' m, regard '+round(J.lacet*180/PI)+'°, vie '+J.vie.toFixed(1)+' sur '+J.vieM+(J.saisi?', saisi':'')+(J.mort?', mort':''));l('Armes',()=>G_ARMES.slots.filter(Boolean).map(s=>s.s?.nom||s.f).join(', '));l('Matériaux',()=>round(P.mat)+', au camp '+round(P.camp.mat)+', en soute '+(P.camp.soute||0));
      l('Ennemis',()=>G_ESSAIM.viv+' proches, '+(G_MAREE.viv-G_MAREE.res)+' en marche');l('Foreuse',()=>round(G_FORAGE.p*100)+' %, camp '+round(G_FORT.coeur*100)+' %, puits état '+P.camp.etat+(P.chantier?', à agrandir':''));l('Ouvrages',()=>{const N={};for(const o of [...P.camp.base,...G_BASE.neufs])N[o.k+(o.m?' à terre':'')]=(N[o.k+(o.m?' à terre':'')]||0)+1;return Object.entries(N).map(([k,n])=>n+' '+k).join(', ')||'aucun'});
      l('Construction',()=>{const p=G_PLAN;return p?.k||p?.sel||p?.dep?'outil '+(p.k||'aucun')+', choisi '+(p.sel?.k||'aucun')+(p.dep?', déplace '+p.dep.k:'')+(p.pq?', refus « '+p.pq+' »':''):''});l('À l’écran',()=>[t('aide'),t('dit'),t('vagueT')].filter(Boolean).join(' | '))}
    l('Fluidité',()=>round(1000/cM)+' images par seconde, finesse '+round(G_R.ech*100)+' %');l('Souris',()=>capture?'prise':'libre'+(refus?', refusée '+refus+' fois':''));l('Fenêtre',()=>innerWidth+' × '+innerHeight+', échelle '+devicePixelRatio);l('Carte graphique',()=>this.carte());l('Navigateur',()=>navigator.userAgent);return L},
  texte(sauv){const E=ERREURS.length?['','Erreurs :',...ERREURS]:[];return [this.mot.trim()||'(pas de description)','',...this.contexte_||this.contexte(),...E,'','Derniers événements :',...JOURNAL.slice(-30),...(sauv&&G_P?['','Sauvegarde :',G_P.exporter()]:[])].join('\n')},
  // L'image se prend juste apres le rendu, avant que la carte graphique ne l'efface
  photo(){this.img=this.png=null;try{G_R.image(.001);const v=$('vue'),c=document.createElement('canvas'),k=min(1,1280/v.width);c.width=round(v.width*k);c.height=round(v.height*k);c.getContext('2d').drawImage(v,0,0,c.width,c.height);this.img=c.toDataURL('image/jpeg',.82);c.toBlob(b=>{this.png=b},'image/png')}catch(e){noter('image impossible : '+e.message)}},
  nom(){const d=new Date(),z=n=>String(n).padStart(2,'0');return 'rapport-derniere-escorte_'+d.getFullYear()+'-'+z(d.getMonth()+1)+'-'+z(d.getDate())+'_'+z(d.getHours())+'h'+z(d.getMinutes())+'.html'},
  // Un seul fichier, qui s'ouvre d'un double-clic : l'image, la phrase, l'etat, et de quoi reprendre la partie au meme point
  page(){const h=t=>String(t).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;'),E=ERREURS.length?'<h2>Erreurs</h2><pre>'+h(ERREURS.join('\n\n'))+'</pre>':'';return `<!doctype html><html lang="fr"><meta charset="utf-8"><title>Rapport, Dernière escorte ${VERSION}</title><style>body{font:16px/1.5 system-ui,sans-serif;background:#16120d;color:#ebe4d6;max-width:62rem;margin:2rem auto;padding:0 1.2rem}img{width:100%}pre{white-space:pre-wrap;overflow-wrap:anywhere;background:#0f0c09;padding:1rem;font-size:14px}h1{font-size:1.6rem}h2{font-size:1.1rem;margin-top:2rem}.m{font-size:1.25rem;white-space:pre-wrap;border-left:3px solid #d8733c;padding-left:1rem}</style><h1>Rapport de bug, Dernière escorte ${VERSION}</h1><p class="m">${h(this.mot.trim()||'(pas de description)')}</p>${this.img?`<img alt="Image du jeu" src="${this.img}">`:''}<h2>État du jeu</h2><pre>${h((this.contexte_||this.contexte()).join('\n'))}</pre>${E}<h2>Derniers événements</h2><pre>${h(JOURNAL.join('\n'))}</pre>${G_P?`<h2>Sauvegarde, à coller dans Réglages pour reprendre au même point</h2><pre>${h(G_P.exporter())}</pre>`:''}</html>`},
  enregistrer(){const u=URL.createObjectURL(new Blob([this.page()],{type:'text/html'})),a=document.createElement('a');a.href=u;a.download=this.nom();document.body.appendChild(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(u),20000);return a.download},
  // Un ticket deja rempli. L'adresse a une longueur maximale : l'image et la sauvegarde n'y entrent pas
  lien(){const q=t=>DEPOT+'?title='+encodeURIComponent('['+VERSION+'] '+(this.mot.trim().replace(/\s+/g,' ').slice(0,70)||'Bug'))+'&body='+encodeURIComponent(t);let t=(this.mot.trim()||'(décris ici ce qui s’est passé)')+'\n\n(Colle l’image ici avec Ctrl + V)\n\n```\n'+[...this.contexte_||this.contexte(),...(ERREURS.length?['',...ERREURS.map(e=>e.slice(0,300))]:[]),'',...JOURNAL.slice(-12)].join('\n');while(q(t+'\n```').length>6500)t=t.slice(0,-120);return q(t+'\n```')},
  ouvrir(){
    if(!G_HUD||G_HUD.sur||G_P.occ||G_P.part)return;this.contexte_=this.contexte();this.photo();if(G_P.etat==='jeu'){liberer_();G_P.pauser()}noter('rapport ouvert');
    G_HUD.pan(`<h2>Signaler un bug</h2><div id="rap"><div><label for="r_mot">Qu’est-ce qui s’est passé ? Qu’est-ce que tu faisais juste avant ?</label><textarea id="r_mot" rows="5" maxlength="1500" spellcheck="true"></textarea><details><summary>Ce que contient le rapport</summary><pre></pre></details></div>${this.img?`<img alt="Image du jeu jointe au rapport" src="${this.img}">`:''}</div><nav class="rapB"><button class="fort" id="r_fic">Enregistrer le rapport</button><button id="r_cop">Copier le texte</button><a id="r_git" target="_blank" rel="noopener">Ouvrir un ticket GitHub</a></nav><p id="r_dit">Le fichier contient l’image, l’état du jeu et ta sauvegarde. Envoie-le à la personne qui t’a donné le jeu. Rien ne part tout seul.</p>`);
    const m=$('r_mot'),dit=t=>{$('r_dit').textContent=t},maj=()=>{this.mot=m.value;$('r_git').href=this.lien()};m.value=this.mot;$('rap').querySelector('pre').textContent=[...this.contexte_,'',...ERREURS,'',...JOURNAL.slice(-30)].join('\n');maj();m.addEventListener('input',maj);
    $('r_fic').addEventListener('click',()=>{dit('Enregistré : '+this.enregistrer()+', dans tes téléchargements. Il ne reste qu’à l’envoyer.')});
    $('r_cop').addEventListener('click',async()=>{const t=this.texte(1);try{await navigator.clipboard.writeText(t);dit('Texte copié. Colle-le dans un message. L’image n’est que dans le fichier.')}catch{m.value=t;m.select();dit('Le navigateur refuse la copie. Le texte est au-dessus : fais Ctrl + C.')}});
    // L'image part dans le presse-papiers au meme clic : dans le ticket, il suffit de coller
    $('r_git').addEventListener('click',()=>{dit('Il faut un compte GitHub, et le ticket est public.');if(this.png&&window.ClipboardItem)navigator.clipboard.write([new ClipboardItem({'image/png':this.png})]).then(()=>dit('Image copiée : colle-la dans le ticket avec Ctrl + V. Il faut un compte GitHub, et le ticket est public.')).catch(()=>{})});setTimeout(()=>m.focus(),80)}
};
addEventListener('keydown',e=>{if(e.code==='F8'&&!e.repeat){e.preventDefault();RAPPORT.ouvrir()}});

// ===== 120-principal.js
// Demarrage et boucle.
let G_R=null,G_CIEL=null;
const TPS=[];const avance=(v,t)=>{if(t&&TPS[TPS.length-1]?.[0]!==t)TPS.push([t,round(performance.now())]);$('avance').style.transform=`scaleX(${v})`;if(t)$('chargeT').textContent=t};
async function demarrer(){
  try{
    G_R=new Rendu($('vue'));await lirePaquet(G_R.r,(v,t)=>avance(v*.7,t));await pause(0);avance(.72,'Terrain');
    G_OMBRES=new Ombres(G_R.r);G_TERRAIN=new Terrain(G_R.scene,G_OMBRES,G_R.r);G_CIEL=new Ciel(G_R.scene,G_R.r);G_CIEL.regler(0);G_FX=new Effets(G_R);G_ESSAIM=new Essaim(G_R.scene,G_OMBRES);G_MAREE=new Maree(G_R.scene);G_CADAVRES=new Cadavres();G_MORCEAUX=new Morceaux();G_DEBRIS=new Debris();passages();avance(.78,'Fort');await pause(0);
    M.arme_precision??=M.arme_rail;M.arme_pistolet??=M.arme_fusil;M.arme_carabine??=M.arme_precision;M.arme_chasse??=M.arme_dispersion;M.arme_riveteuse??=M.arme_fusil;M.arme_pm??=M.arme_fusil;for(const [f,r] of [['lance','rail'],['rayon','rail'],['essaim','roquette'],['plasma','trou'],['pieu','rail'],['masse','roquette'],['bouclier','dispersion'],['canon','roquette'],['mortier','roquette'],['ventouse','roquette'],['balise','pistolet']])if(!M['arme_'+f]){console.warn('modele absent, doublure : arme_'+f);M['arme_'+f]=M['arme_'+r]}for(const [n,r] of [['camion_9','conteneur'],['roulotte','conteneur'],['citerne_eau','conteneur'],['barricade','sacs'],['plancher','dalle'],['tour_guet','puits_trepied'],['tour_haute','puits_derrick'],['comptoir_armes','caisses_camp'],['comptoir_chantier','caisses_camp'],['comptoir_radio','caisses_camp']])if(!M[n]&&M[r])console.warn('modele absent, doublure :',n),M[n]=M[r];G_BASE=new Base();G_BASE.regler(0,0);G_FORT=new Fort(G_R.scene,G_OMBRES);G_ESSAIM.butsFort=()=>G_FORT.butsFort();G_P=new Partie();G_J=new Heros(G_R.scene,G_OMBRES);G_VEST=new Vestiaire(G_R.scene,G_OMBRES);G_ARMES=new Arsenal(G_R.scene,G_OMBRES);G_TOURS=new Tourelles(G_R.scene,G_OMBRES);G_COLOSSES=new Colosses(G_R.scene,G_OMBRES);G_ROBOTS=new Robots(G_R.scene,G_OMBRES);G_BAUDETS=new Baudets(G_R.scene,G_OMBRES);G_FORAGE=new Forage(G_R.scene,G_OMBRES);G_NAVETTE=new Navette(G_R.scene,G_OMBRES);G_GEANTS=new Lointains(G_R.scene,G_OMBRES);GEANTS.push(new Fourmilion(G_R.scene,G_OMBRES),new Reine(G_R.scene,G_OMBRES),...G_COLOSSES.L,G_PONDEUSE=new Pondeuse(G_R.scene,G_OMBRES),...PONTES);G_CERVEAU=new Cerveau();if(typeof Decor!=='undefined')G_DECOR=new Decor(G_R.scene,G_OMBRES);
    G_SOLIDES=new Solides();G_EPAVES=new Epaves();G_ESSAIM.surMort=(i,E,o)=>{if(G_P.etat==='titre'||G_P.gagne)return;if(o?.reserve){G_P.tueReserve();return}if(!o?.par||o.par==='poste'){G_P.moi++;G_HUD?.prise(ESP.indexOf(E))}G_P.gain(ESP.indexOf(E),o?.par);if(!G_P.gagne)G_ARMES.unMort(1,o?.par==='tour'||o?.par==='colosse')};G_CIEL.foudre=()=>{const d=hasard(.4,2.4);setTimeout(()=>G_SON?.j('tonnerre',hasard(.5,1)),d*1000)};G_R.ech=G_P.reg.ech;G_R.taille();avance(.84,'Sons et effets');await pause(0);const chauffe=prechauffer();
    G_SON=new Son();G_SON.vol=G_P.reg.vol;G_SON.mus=G_P.reg.mus;await G_SON.preparer(v=>avance(.84+.10*v));avance(.95,'Dernières vérifications');TPS.push(['chauffe',round(performance.now())]);await chauffe;TPS.push(['objets',round(performance.now())]);G_DRAPEAU=new Drapeau(G_R.scene);G_PLAN=new Plan();G_HUD=new Interface();
    
    G_P.titre();for(let k=0;k<3;k++)boucle1(.016);TPS.push(['tour',round(performance.now())]);tourDeChauffe();TPS.push(['portraits',round(performance.now())]);try{G_HUD.vignettes(1)}catch(e){console.warn('portraits',e)}
    let d=performance.now();const boucle=t=>{requestAnimationFrame(boucle);const dr=t-d;d=t;if(DEV.FIGE)return;cadence(dr);boucle1(min(.05,max(.001,dr/1000)))};requestAnimationFrame(boucle);avance(1);$('charge').hidden=true;window.PRET=true;
  }catch(e){console.error(e);const t=String(e.message||e);$('chargeT').textContent=(/webgl|context/i.test(t)?'Ce navigateur n’accède pas à la carte graphique (WebGL 2). Ouvre le jeu dans Chrome ou Edge à jour, avec l’accélération matérielle activée.':/illisible|incomplet|decod/i.test(t)?'Le jeu est mal arrivé. Recharge la page.':/telecharg/i.test(t)?'La connexion a coupé. Recharge la page : ce qui est déjà arrivé est gardé.':'Le jeu n’a pas pu démarrer.')+' ('+t+')';{const b=document.createElement('button');b.textContent='Enregistrer un rapport';b.onclick=()=>{b.textContent='Enregistré : '+RAPPORT.enregistrer()};$('chargeT').append(b)}}
}
// Tous les programmes graphiques sont compiles pendant le chargement, en parallele : aucun a-coup au premier tir ni a la premiere explosion
function prechauffer(){
  const r=G_R.r,c=G_R.cam,m=G_TERRAIN.marques,L=[[G_R.scene,c],[G_R.fx,c],[G_OMBRES.scene,G_OMBRES.c[0].c],...Passe.L.map(p=>[p.s,camPlate])],A=[];
  try{for(const [s,k] of L)A.push(r.compileAsync(s,k));for(const q of [m.m2,m.m1]){m.q.material=q;A.push(r.compileAsync(m.s,camPlate))}}catch(e){console.warn('prechauffage',e)}
  return Promise.race([Promise.allSettled(A),pause(25000)]);
}
// La carte graphique finalise une matiere a son premier dessin : on les dessine toutes une fois, a vide, sous l'ecran de chargement
function tourDeChauffe(){
  const V=[];for(const s of [G_R.scene,G_R.fx,G_OMBRES.scene])s.traverse(o=>{if(!o.isMesh&&!o.isPoints)return;const g=o.geometry,i=g.isInstancedBufferGeometry;V.push([o,o.visible,i?g.instanceCount:0,o.actif,i]);if(i&&!g.instanceCount)g.instanceCount=1;o.visible=true;if(o.actif!==undefined)o.actif=true});
  try{G_R.image(.016);G_R.image(.016)}catch(e){console.warn('chauffe',e)}
  // A l'envers : une geometrie partagee par le rendu et les ombres figure deux fois, la premiere valeur est la bonne
  for(const [o,v,n,a,i] of V.reverse()){o.visible=v;if(i)o.geometry.instanceCount=n;if(a!==undefined)o.actif=a}
}
// Si l'image ralentit durablement, on baisse sa finesse par paliers. Quinze secondes fluides, et on tente de remonter d'un cran ;
// si ce cran fait de nouveau ralentir, il devient la limite : l'image ne fait jamais le yoyo
let cM=16,cN=0,cOk=0,cEssai=0,cMax=1;function cadence(ms){
  if(ms>200||document.hidden)return;cM+=(ms-cM)*.03;cN++;const but=min(G_P.reg.ech,cMax),poser=e=>{cN=0;cOk=0;cM=17;G_R.ech=e;G_R.taille()};
  if(cN>150&&cM>23&&G_R.ech>.62){if(cEssai)cMax=G_R.ech-.05;cEssai=0;poser(max(.6,G_R.ech-.1))}
  else if(cM<18.6&&G_R.ech<but-.01){cOk+=ms;if(cOk>15000){cEssai=1;poser(min(but,G_R.ech+.1))}}else{cOk=0;if(cN>1800)cEssai=0}
}
function pasJeu(dt,dr=dt){
  dtG=dt;U.temps.value+=dt;G_FX.vieillir(dt);const jeu=G_P.etat==='jeu'||G_P.etat==='mort',ac=G_P.etat==='jeu'&&(capture||!!DEV.ROBOT);if(DEV.ROBOT&&jeu)DEV.ROBOT(dt);
  if(jeu){rappeler(dt);G_P.maj(dt,dr);if(G_P.etat==='butin'||G_P.etat==='pause'){appuis.length=0;return}G_CERVEAU.maj(dt)}else if(G_P.etat==='fin')rappeler(dt);if(jeu||G_P.etat==='fin'){G_TOURS.maj(dt,G_J,ac);G_J.maj(dt,dr,ac);G_ARMES.maj(dt,G_J,ac)}appuis.length=0;
  if(U.nuit.value>.2)for(const l of U.lampes.value)if(l.w)G_FX.p(HALO,l.x,l.y,l.z,0,0,0,.05,.42,.40,.60*U.nuit.value,.34*U.nuit.value,.14*U.nuit.value,.5);
  G_ESSAIM.maj(dt,G_J);G_MAREE.maj(dt);for(const g of GEANTS)g.maj(dt,G_J);G_COLOSSES.maj(dt);G_ROBOTS.maj(dt);G_BAUDETS.maj(dt);G_FORAGE.maj(dt,jeu&&G_CERVEAU.fini);G_NAVETTE.maj(dt);G_EPAVES.maj(dt);G_GEANTS.maj(dt);if(jeu&&!G_J.saisi)G_CADAVRES.pietiner(dt,G_J);G_FORT.maj(dt);G_DEBRIS.maj(dt);G_MORCEAUX.maj(dt);G_DECOR?.maj(dt);masse(dt,jeu);G_SISMIQUE*=exp(-dt*2.5);
}
// La masse souleve la poussiere et fait vibrer le sol : on la sent avant de la distinguer
function masse(dt,jeu){const E=G_ESSAIM,n=E.n;if(!n||E.viv<12)return;if(jeu)G_SISMIQUE=max(G_SISMIQUE,min(.42,E.viv*.00016+E.pres*.022));const sec=1-.85*U.pluie.value;let k=min(9,E.viv*.05*dt*60/16)*sec*G_FX.qual;while(random()<k){k--;const i=floor(random()*n);if(fEt[i]!==1||fAm[i]<.45||LISSE[icm(fX[i],fZ[i])])continue;const x=fX[i],z=fZ[i],g=fEsp[i]===1?1.7:1;G_FX.p(FUMEE,x-sin(fCap[i])*2,fY[i]+.3,z-cos(fCap[i])*2,fVX[i]*.25+autour0(1),hasard(.4,1.5),fVZ[i]*.25+autour0(1),hasard(1.8,4),.7*g,hasard(2.6,5.4)*g,.37,.31,.24,.20,.7,-.12,0,1)}}
// Tant que le navigateur n'a pas donne la souris, le jeu attend au lieu de tourner sans toi
let sansPrise=0;
function boucle1(dr){
  RAPPORT.suivre();
  const c=G_R.cam,e=G_P.etat,libre=e==='jeu'&&!capture&&!DEV.ROBOT;sansPrise=libre?sansPrise+dr:0;const arr=e==='pause'||e==='butin'||e==='plan'||libre;let dt=dr;
  if(!arr&&!DEV.STOP){const v=G_TEMPS.maj(dr);dt=dr*v;pasJeu(dt,dr);if(G_P.veutPlan)G_P.ouvrirPlan()}else{appuis.length=0;souris.dx=souris.dy=0;dt=0}
  if(e==='titre'){G_J.camera(.016);G_PLAN?.camera(dr);G_J.cache=false;G_J.point.set(26,Y0+3,-60);G_J.animer(dr)}else if(e==='plan'){G_PLAN.camera(dr);G_J.cache=false}else{G_PLAN?.cacher()}G_DRAPEAU?.maj();
  
  // La lunette perce la brume
  {const l=e==='jeu'?G_J.lunette||0:0,b=G_CIEL.br0;if(b){U.brume.value.x=b.x*(1-.62*l);U.brume.value.w=b.w*(1-.62*l)}}
  U.heros.value.copy(G_J.p).setY(G_J.p.y+1.75);if(G_J.saisi||G_J.mort)U.heros.value.copy(G_J.p).setY(G_J.p.y+1.2).lerp(c.position,.62);if(e==='titre'||e==='plan')U.heros.value.y=-999;G_J.dessiner();G_ARMES.dessiner();G_TOURS.dessiner(c,G_ESSAIM.fr);GEANTS[0].dessiner(c);GEANTS[1].dessiner(c);G_PONDEUSE.dessiner(c);G_COLOSSES.dessiner(c);G_ROBOTS.dessiner(c);G_BAUDETS.dessiner(c);G_FORAGE.dessiner(c);G_NAVETTE.dessiner(c);G_GEANTS.dessiner(c);G_MAREE.envoyer();G_DECOR?.dessiner(c,G_ESSAIM.fr);G_ESSAIM.dessiner(c);G_FORT.dessiner(c,G_ESSAIM.fr);tActeurs.needsUpdate=true;
  G_FX.maj(dt);G_CIEL.maj(dt,c);G_TERRAIN.suivre(c);G_TERRAIN.envoyer();G_TERRAIN.marques.maj(dt);
  const u=G_R.fin.u,J=G_J,E=G_CIEL.E,m=J.mort;u.e.value.x=E.ex;u.degat.value+=((e==='jeu'||e==='mort'?lim(J.deg*.62+(J.vie<1.05&&!m?.16+.10*sin(U.temps.value*6):0)+(m?.25:0),0,.9):0)-u.degat.value)*vers(14,dr);u.flash.value=lim(G_FX.flash*.5+(G_CIEL.eclat||0)*.05,0,.6);u.gris.value+=((m?.55:J.vie<1.05?.30:0)-u.gris.value)*vers(2.5,dr);u.pluieE.value=E.pluie*(e==='titre'?.4:.8);u.suc.value=J.visiere;u.voile.value+=((J.saisi?.7:.15+.35*lim(G_SON?.peur||0,0,1))-u.voile.value)*vers(3,dr);u.noir.value=m?rampe(m,4.2,5.6)*.55:0;{const w=e==='jeu'&&!m?lim((G_ESSAIM.pres-2)/7,0,1):0;U.cerne.value+=(w-U.cerne.value)*vers(3,dr)}u.mv.value=G_R.fait?.42*(1-.65*U.cerne.value):0;G_R.vo.u.dens.value=E.vo;
  // Lumieres vives reprises dans l'air : tirs, explosions, feux
  const L=G_FX.lum,vl=G_R.vo.u;for(let i=0;i<4;i++){const l=L[i];vl.lP.value[i].set(l.l.position.x,l.l.position.y,l.l.position.z,l.f>1?l.l.distance:0);vl.lC.value[i].copy(l.l.color).multiplyScalar(l.f*.0022)}
  if(e==='jeu'||e==='mort'||e==='pause')G_HUD?.maj(dr);G_SON?.maj(dr);G_R.image(dr);
}
addEventListener('resize',()=>G_R?.taille());
demarrer();

})();