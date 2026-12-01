import json,os
from urllib.request import*
U=os.environ["MAKEFUN_ENV_URL"]
DS=((0,1),(2,3))
S=[-1]*128;J=[-1]*128
MP=[0]*32;KP=[0]*32
for q in range(32):
 r=q>>2;f=(q&3)*2+(r&1);v=(0,0,2,4,7,11,16,0)[r]
 if 1<r<6 and 1<f<6:v+=3
 if f%7==0:v-=1
 if r<1:v+=8*(f in(2,6))+4*(f==4)
 MP[q]=v;KP[q]=3*(min(f,7-f)+min(r,7-r))-6
 for d in range(4):
  a=r+1-d//2*2;b=f-1+d%2*2
  S[q*4+d]=a*4+(b-(a&1))//2 if 0<=a<8 and 0<=b<8 else -1
for q in range(32):
 for d in range(4):
  t=S[q*4+d];J[q*4+d]=S[t*4+d] if t>=0 else -1
M=10**5;TT={};HI=[0]*1024
N=0;L=10**4;X=0
def jp(ms,st,sq,kg,ds,oc,tm,tk,cr):
 ny=0
 for d in ds:
  ln=J[sq*4+d]
  if ln<0 or oc>>ln&1:continue
  md=S[sq*4+d]
  if not tm>>md&1:continue
  ny=1;t2=tk|1<<md
  if not kg and (ln>>2)==cr:ms.append((st|ln<<5|1024,t2))
  else:jp(ms,st,ln,kg,ds,oc^1<<md,tm^1<<md,t2,cr)
 if not ny and tk:ms.append((st|sq<<5,tk))
def gn(b,w,k,sd):
 us,tm=(b,w) if sd==0 else (w,b);oc=b|w;ms=[];u=us;cr=7*(1-sd)
 while u:
  l=u&-u;sq=l.bit_length()-1;u^=l;kg=k>>sq&1
  jp(ms,sq,sq,kg,(0,1,2,3) if kg else DS[sd],oc^l,tm,0,cr)
 if ms:return ms
 u=us
 while u:
  l=u&-u;sq=l.bit_length()-1;u^=l;kg=k>>sq&1
  for d in (0,1,2,3) if kg else DS[sd]:
   t=S[sq*4+d]
   if t>=0 and not oc>>t&1:ms.append((sq|t<<5|(1024 if not kg and (t>>2)==cr else 0),0))
 return ms
def ev(b,w,k,sd):
 mt=0;ps=0;m=b|w
 while m:
  l=m&-m;sq=l.bit_length()-1;m^=l;sg=1 if b>>sq&1 else -1;q=sq if sg>0 else 31-sq
  if k>>sq&1:mt+=sg*130;ps+=sg*KP[q]
  else:mt+=sg*100;ps+=sg*MP[q]
 s=mt+ps+mt*(24-(b|w).bit_count())//96
 return s*(1,-1)[sd]
def mk(b,w,k,sd,pk,cp):
 f=pk&31;t=(pk>>5)&31;z=(1<<f)|(1<<t)
 u,v=(b,w) if sd==0 else (w,b)
 u^=z;v&=~cp
 nk=k&~cp
 if k>>f&1:nk^=z
 elif pk>>10&1:nk|=1<<t
 return (u,v,nk) if sd==0 else (v,u,nk)
def ng(b,w,k,sd,qu,pl,dp,al,be):
 global N,X
 N+=1
 if N>=L:X=1;return 0
 if qu>39:return 0
 ky=(b,w,k,sd,qu);e=TT.get(ky);tm=-1;tc=0
 if e and e[0]>=dp:
  s=e[1]
  if e[2]==1 or e[2]==2 and s>=be or e[2]==3 and s<=al:return s
  tm=e[3];tc=e[4]
 ms=gn(b,w,k,sd)
 if not ms:return -M+pl
 cp=ms[0][1]!=0
 if dp<=0 and not cp:return ev(b,w,k,sd)
 def ok(x):
  pk,cc=x
  if pk==tm and cc==tc:return 1<<30
  if cc:return (1<<29)+cc.bit_count()*16+(cc&k).bit_count()*4+(pk>>10&1)
  if pk>>10&1:return 1<<28
  return HI[pk&1023]
 ms.sort(key=ok,reverse=True)
 a0=al;bs=-M-1;bm,bc=ms[0]
 for pk,cc in ms:
  nb,nw,nk=mk(b,w,k,sd,pk,cc)
  s=-ng(nb,nw,nk,1-sd,0 if cc else qu+1,pl+1,dp-1,-be,-al)
  if X:return 0
  if s>bs:bs=s;bm=pk;bc=cc
  if s>al:al=s
  if al>=be:
   if not cc:HI[pk&1023]+=dp*dp
   break
 fl=1+2*(bs<=a0)+(bs>=be)
 TT[ky]=(dp,bs,fl,bm,bc)
 return bs
def ap(b,w,k,sd,qu,mv):
 p=[(ord(mv[i])-97,int(mv[i+1])) for i in range(0,len(mv),2)];cp=0
 for (a,b2),(c,d2) in zip(p,p[1:]):
  r=(b2+d2)//2-1;f=(a+c)//2;cp|=1<<(r*4+(f-(r&1))//2)
 ff,fr=p[0];tf,tr=p[-1]
 f=(fr-1)*4+(ff-((fr-1)&1))//2;t=(tr-1)*4+(tf-((tr-1)&1))//2
 cr=tr==8-sd*7
 nb,nw,nk=mk(b,w,k,sd,f|t<<5|cr<<10,cp)
 return nb,nw,nk,0 if cp else qu+1
def choose(g):
 global N,X
 bd,sc,qu=g["position"].split();sd="bw".index(sc);qu=int(qu)
 b=w=k=0
 for i,ch in enumerate(bd):
  v=".bBwW".index(ch)
  if v:
   if v<3:b|=1<<i
   else:w|=1<<i
   if v%2==0:k|=1<<i
 lm=g["legal_moves"]
 if len(lm)==1:return lm[0]
 if len(TT)>400000:TT.clear()
 kd=[]
 for mv in lm:
  nb,nw,nk,q2=ap(b,w,k,sd,qu,mv)
  kd.append([mv,nb,nw,nk,q2,0])
 N=0
 for d in range(12):
  X=0;al=-M-1;be=M+1
  for e in kd:
   s=-ng(e[1],e[2],e[3],1-sd,e[4],1,d,-be,-al)
   if X:break
   e[5]=s
   if s>al:al=s
  if X:break
  kd.sort(key=lambda e:e[5],reverse=True)
 return kd[0][0]
def post(p,o):
 r=Request(U+p,data=json.dumps(o).encode())
 try:
  with urlopen(r) as x:return json.load(x)
 except Exception:return{"_err":1}
if __name__=="__main__":
 while True:
  g=post("/game",{})
  if g.get("status")=="done":break
  while g.get("status")=="your_move":
   lm=g["legal_moves"]
   try:mv=choose(g)
   except Exception:mv=lm[0]
   n=g["game"]
   h=post("/move",{"game":n,"move":mv})
   if "_err" in h:h=post("/move",{"game":n,"move":lm[0]})
   if "_err" in h:h=post("/resign",{"game":n})
   g=h
