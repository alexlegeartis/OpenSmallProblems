C="#include <stdint.h>\n#include <stddef.h>\n#include <stdlib.h>\n#include <stdio.h>\n#include <time.h>\n#ifndef N\n#define N 92\n#endif\n#define W ((N+63)/64)\ntypedef uint64_t U;\ntypedef struct {U x[W];} M;\nstatic M* D;\nstatic const unsigned char* E4;\nstatic unsigned char E4scaled[N*N];\nstatic int seq[48],ans[48],goal,stop,right_limit=99;\nstatic const int right_start=N-52;\nstatic const int minspan[26]={0,0,1,2,3,10,15,23,30,41,48,52,53,57,70,77,92,100,117,126,127,0,0,0,0,0};\nstatic uint64_t tick,nodes[48],limit;\nstatic inline int gc(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}\nvoid set_e4(const unsigned char* Q){\n E4=Q;\n for(int u=1;u<N;u++)for(int v=u+1;u+v<N;v++){\n   int d=gc(u,v); E4scaled[u*N+v]=Q[(u/d)*N+v/d];\n }\n}\nstatic inline int ix(int i,int j,int k){return i+j*(j-1)/2+k*(k-1)*(k-2)/6;}\nstatic inline int pop(M A){int t=0;for(int w=0;w<W;w++)t+=__builtin_popcountll(A.x[w]);return t;}\nstatic inline int any(M A){for(int w=0;w<W;w++)if(A.x[w])return 1;return 0;}\nstatic inline int low(M A){for(int w=0;w<W;w++)if(A.x[w])return (w<<6)+__builtin_ctzll(A.x[w]);return N;}\nstatic inline void rem(M* A,int j){A->x[j>>6]&=~(1ull<<(j&63));}\nstatic inline void set(M* A,int j){A->x[j>>6]|=1ull<<(j&63);}\nstatic inline void clear(M* A,int x){\n int k=x>>6; if(k>=W){for(int w=0;w<W;w++)A->x[w]=0;return;}\n for(int w=0;w<k;w++)A->x[w]=0;\n if(x&63)A->x[k]&=~((1ull<<(x&63))-1);\n}\nstatic inline void out(M* A,int i,int j,int k,int l){\n M B=D[ix(j-i,k-i,l-i)];int q=i>>6,r=i&63;\n for(int w=q;w<W;w++){U t=B.x[w-q]<<r;if(r&&w>q)t|=B.x[w-q-1]>>(64-r);A->x[w]&=~t;}\n}\nstatic inline int ob4(int u,int v){return E4scaled[u*N+v];}\nstatic inline void add4(M* T,int n,int x){if(!E4)return;for(int b=1;b<n;b++)for(int a=0;a<b;a++){\n int u=seq[b]-seq[a],v=x-seq[a],y=x+u;if(y<N&&ob4(u,v))rem(T,y);\n}}\nstatic inline int span_lower(const int* Z,int s){\n int lower=0;\n for(int t=2;t<=s+1&&t<=25;t++){int y=Z[s+1-t]+minspan[t];if(y>lower)lower=y;}\n if(s==goal-1 && right_limit<goal){int y=Z[s-right_limit]+52;if(y>lower)lower=y;}\n return lower;\n}\n// Earliest-fit maximizes the number allowed by consecutive-window cap constraints.\nstatic inline int dense_possible(int s,M P){\n int Z[48],right=0;for(int j=0;j<s;j++){Z[j]=seq[j];right+=seq[j]>=right_start;}\n if(right>right_limit)return 0;\n while(s<goal){\n  clear(&P,span_lower(Z,s));\n  if(pop(P)<goal-s)return 0;\n  int x=low(P);if(x>=N)return 0;\n  if(x>=right_start&&++right>right_limit)return 0;\n  Z[s++]=x;rem(&P,x);\n }\n return 1;\n}\nint init(const unsigned char *bad){\n D=calloc(N*(N-1)*(N-2)/6,sizeof(M));if(!D)return 0;\n for(int i=1;i<N-3;i++)for(int j=i+1;j<N-2;j++)for(int k=j+1;k<N-1;k++){\n  M T={{0}};int g=gc(gc(i,j),k);\n  for(int l=k+1;l<N;l++){int q=gc(g,l),L=l/q;\n   if(L<=51&&bad[((i/q*52+j/q)*52+k/q)*52+L])set(&T,l);\n  }\n  D[ix(i,j,k)]=T;\n }\n return 1;\n}\nstatic int rec(int n,M P){\n nodes[n]++;if(++tick>=limit){stop=1;return 0;}\n if(n>=4&&n+pop(P)<goal)return 0;\n if(n>=4&&!dense_possible(n,P))return 0;\n clear(&P,span_lower(seq,n));\n int left=pop(P);\n while(left-->=goal-n){\n  int x=low(P);rem(&P,x);\n  if(x+minspan[goal-n]>=N)break;\n  if(n<goal-right_limit && x+minspan[goal-right_limit-n]>=right_start)break;\n  seq[n]=x;\n  if(n+1==goal){for(int r=0;r<goal;r++)ans[r]=seq[r];return 1;}\n  M T=P;\n  for(int c=n-1;c>=2;c--){\n   for(int b=c-1;b>=1;b--)for(int a=b-1;a>=0;a--)out(&T,seq[a],seq[b],seq[c],x);\n   if(n+1+pop(T)<goal)break;\n  }\n  if(n+1+pop(T)<goal)continue;\n  add4(&T,n,x);\n  if(n+1+pop(T)<goal)continue;\n  if(rec(n+1,T))return 1;\n  if(stop)return 0;\n }\n return 0;\n}\nint solve(int m,U cap,U *result,int *solution,int a0,int a1){\n goal=m;limit=cap;tick=0;stop=0;seq[0]=0;\n for(int i=0;i<48;i++)nodes[i]=0;\n int r=0;right_limit=99;\n for(int x=a0;x<=a1&&x<N&&!stop&&!r;x++){\n  M P={{0}};seq[1]=x;\n  for(int y=x+1;y<N;y++)set(&P,y);\n  r=rec(2,P);\n }\n for(int j=0;j<48;j++)result[j]=nodes[j];\n if(r)for(int j=0;j<goal;j++)solution[j]=ans[j];\n return r?1:stop?-1:0;\n}\nint filter_profiles(U *a,int len,const unsigned char* bad,int *min_out){\n int n=0;*min_out=99;\n for(int i=0;i<len;i++){\n  int p[16],r=0;\n  U b=a[i];for(;b;b&=b-1)p[r++]=__builtin_ctzll(b);\n  int no=0;\n  for(int A=0;A<r-4&&!no;A++)for(int B=A+1;B<r-3&&!no;B++)\n   for(int C=B+1;C<r-2&&!no;C++)for(int D0=C+1;D0<r-1&&!no;D0++){\n    int i=p[B]-p[A],j=p[C]-p[A],k=p[D0]-p[A],g=gc(gc(i,j),k);\n    for(int E=D0+1;E<r;E++){\n     int h=p[E]-p[A],d=gc(g,h);\n     if(bad[((i/d*52+j/d)*52+k/d)*52+h/d]){no=1;break;}\n    }\n   }\n  if(!no){a[n++]=a[i];if(p[r-1]<*min_out)*min_out=p[r-1];}\n }\n return n;\n}\nint finish_profiles(const U *profiles,int len,int L,int m,U cap,U* result,int* solution,int l_idx,int r_idx,U* counters){\n goal=m;limit=cap;tick=0;stop=0;\n for(int j=0;j<48;j++)nodes[j]=0;\n U done=0,skipped=0,passes=0;\n int r=0;\n for(int i=l_idx;i<r_idx&&i<len&&!stop&&!r;i++){\n  U profile=profiles[i];if(!profile||(profile&1)==0)return -2;\n  int k=0;\n  for(;profile;profile&=profile-1)seq[k++]=__builtin_ctzll(profile);\n  if(seq[k-1]>=L){skipped++;continue;}\n  if(E4){int fail=0;for(int c=2;c<k&&!fail;c++)for(int b=1;b<c&&!fail;b++)for(int a=0;a<b;a++){\n   int u=seq[b]-seq[a],v=seq[c]-seq[a],y=seq[c]+u;\n   if(y<L&&(profiles[i]>>y&1)&&ob4(u,v)){fail=1;break;}\n  }if(fail){skipped++;continue;}}\n  M P={{0}};for(int j=L;j<N;j++)set(&P,j);\n  for(int d=3;d<k;d++)for(int c=2;c<d;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++)\n   out(&P,seq[a],seq[b],seq[c],seq[d]);\n  right_limit=k;\n  for(int c=2;c<k;c++)add4(&P,c,seq[c]);\n  if(dense_possible(k,P)){passes++;r=rec(k,P);}\n  done++;\n }\n counters[0]=done;counters[1]=skipped;counters[2]=passes;counters[3]=tick;\n for(int j=0;j<48;j++)result[j]=nodes[j];\n if(r)for(int j=0;j<goal;j++)solution[j]=ans[j];\n return r?1:stop?-1:0;\n}"
from zipfile import ZipFile
from pathlib import Path
from math import gcd,isqrt
from hashlib import sha256
import numpy as np,ast,re,os,subprocess,ctypes,time,json,sys
input_archive = Path(sys.argv[1] if len(sys.argv)>1 else 'gjx-official.zip')
assert sha256(input_archive.read_bytes()).hexdigest() == 'ba50b834e2d571f9c39f6ce0939131cfaf961ac3bdb65edd7a22233c25ec6637'
with ZipFile(input_archive) as z:
 tb=set(ast.literal_eval(z.read('JCM121230sup/TB5.sage').decode().split('=',1)[1].strip()))
 src=z.read('JCM121230sup/5tuples_output.m').decode()
 K={int(m[1]) for m in re.finditer(r'^<(\d+),\s*\{[^}]+\},\s*true,',src,re.M)}
 assert len(tb)==85173 and len(K)==26589
 diff=tb-K
 bad=np.ones(52**4,dtype=np.uint8)
 from itertools import combinations
 for a,b,c,d in combinations(range(1,52),4):
  f=1|(1<<a)|(1<<b)|(1<<c)|(1<<d)
  r=1|(1<<(d-c))|(1<<(d-b))|(1<<(d-a))|(1<<d)
  bad[((a*52+b)*52+c)*52+d]=min(f,r) not in diff
 warm={k:np.array(ast.literal_eval(z.read(f'JCM121230sup/TB{k}.sage').decode().split('=',1)[1].strip()),dtype=np.uint64) for k in range(5,13)}
def native(C,N):
 a,b=os.memfd_create('rd.o'),os.memfd_create('rd.so');X=f'/proc/self/fd/{a}';Y=f'/proc/self/fd/{b}'
 asm=subprocess.check_output(['gcc',f'-DN={N}','-march=native','-O3','-fPIC','-S','-x','c','-o','-','-'],input=C.encode())
 subprocess.run(['as','-o',X,'-'],input=asm,pass_fds=(a,),check=True)
 subprocess.run(['ld','-shared','-o',Y,X],pass_fds=(a,b),check=True)
 d=ctypes.CDLL(Y)
 d.init.argtypes=[ctypes.c_void_p]
 d.solve.argtypes=[ctypes.c_int,ctypes.c_uint64,ctypes.c_void_p,ctypes.c_void_p,ctypes.c_int,ctypes.c_int]
 d.filter_profiles.argtypes=[ctypes.c_void_p,ctypes.c_int,ctypes.c_void_p,ctypes.c_void_p]
 d.finish_profiles.argtypes=[ctypes.c_void_p,ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.c_uint64,ctypes.c_void_p,ctypes.c_void_p,ctypes.c_int,ctypes.c_int,ctypes.c_void_p]
 return d
R4 = "#include <stdint.h>\n#include <stdlib.h>\ntypedef int64_t I;\nstatic int *R[60000], L[60000];\nstatic unsigned char *S[60000];\nint initmod(int M){\n if(S[M])return 1;\n S[M]=calloc(M,1);R[M]=calloc(M,sizeof(int));\n if(!S[M]||!R[M])return 0;\n for(I x=0;x<M;x++){int y=(int)(x*x%M);if(!S[M][y])R[M][L[M]++]=y;S[M][y]=1;}\n return 1;\n}\nint local(I A,I B,I D,int M){\n if(!initmod(M))return -1;\n int a=(A%M+M)%M,b=(D%M+M)%M,c=((B/D)%M+M)%M;\n for(int i=0;i<L[M];i++){\n  I x=R[M][i],k=((I)a*x)%M,u=x*x%M;\n  if(S[M][((I)b+k+(I)c*u)%M]||S[M][((I)c+k+(I)b*u)%M])return 1;\n }\n return 0;\n}\n"
a,b=os.memfd_create('iso.o'),os.memfd_create('iso.so');X=f'/proc/self/fd/{a}';Y=f'/proc/self/fd/{b}'
asm=subprocess.check_output(['gcc','-O3','-fPIC','-S','-x','c','-o','-','-'],input=R4.encode())
subprocess.run(['as','-o',X,'-'],input=asm,pass_fds=(a,),check=True)
subprocess.run(['ld','-shared','-o',Y,X],pass_fds=(a,b),check=True)
d4=ctypes.CDLL(Y)
d4.local.argtypes=[ctypes.c_int64,ctypes.c_int64,ctypes.c_int64,ctypes.c_int]
def factor(n):
 n=abs(n);out=[];p=2
 while p*p<=n:
  if n%p==0:
   out.append(p)
   while n%p==0:n//=p
  p+=1
 if n>1:out.append(n)
 return out
def desc(A,B):
 ps=sorted(set(factor(2*B*(A*A-4*B))))
 Ds=[1]
 for p in factor(B):Ds += [p*x for x in Ds[:]]
 Ds += [-x for x in Ds[:]]
 L=[]; cert=[]
 for D in Ds:
  if D<0 and B>0 and A<=0:cert.append((D,'real'));continue
  for M in [64,9,1024,729,*[p for p in ps if p>=5],*[p*p for p in ps if p>=5]]:
   r=d4.local(A,B,D,M)
   assert r in (0,1)
   if not r:cert.append((D,M));break
  else:L.append(D)
 return sorted(L),cert

def quad_table(N):
 E=np.zeros(N*N,dtype=np.uint8); good=[]; t0=time.time()
 for u in range(1,(N-1)//2+1):
  for v in range(u+1,N-u):
   if gcd(u,v)!=1 or all(isqrt(n)**2==n for n in (u,v,u+v)):continue
   for A,B in [(u*u+v*v,u*u*v*v),(v*v-2*u*u,-u*u*(v*v-u*u)),(u*u-2*v*v,v*v*(v*v-u*u))]:
    L1,C1=desc(A,B)
    # Empty is impossible by identity; if at least five, dual identity alone rules out a proof.
    assert L1
    if len(L1)>4:continue
    L2,C2=desc(-2*A,A*A-4*B)
    assert L2
    if len(L1)*len(L2)<=4:
     E[u*N+v]=1
     good.append((u,v,A,B,L1,L2,C1,C2))
     break
 print('certified symmetric rank-zero',N,len(good),sha256(E.tobytes()).hexdigest(),'seconds',time.time()-t0,flush=True)
 return E,good
N=145; L=52; target=20
d=native(C,N); assert d.init(bad.ctypes.data)
E,certificates=quad_table(N)
assert len(certificates)==1111 and sha256(E.tobytes()).hexdigest()=='43b6842987d05b86e5ff9ede7f7061ee4178a587076017f494ee643489bfb92e'
d.set_e4.argtypes=[ctypes.c_void_p]; d.set_e4(E.ctypes.data)
if '--print-certificates' in sys.argv:
 print('symmetric-rankzero-records',json.dumps(certificates))
run_mode='--full' in sys.argv
pref_lengths={10:4,9:4164,8:138472,7:599742}
want_range='--range' in sys.argv
resume='--resume' in sys.argv
if resume: assert run_mode and not want_range
all_rows=[]
started=time.monotonic()
shard_bounds={10:[0,4],9:[0,4164],8:[0,138472],7:[0,37483,187419,299871,449806,599742],6:[0,36310,108931,254172,580966]}
planned={10:[3],9:[5],8:[50],7:[55,45,55,45,35],6:[40,40,45,47]}
n_complete=0
for k in ((7,6) if resume else (10,9,8,7,6)):
 if want_range:
  a=sys.argv.index('--range'); kk,l0,h0=map(int,sys.argv[a+1:a+4])
  if k!=kk:continue
 A=warm[k]; p=ctypes.c_int()
 n=d.filter_profiles(A.ctypes.data,len(A),bad.ctypes.data,ctypes.byref(p)); B=set()
 assert (n,p.value)=={10:(2,48),9:(2082,41),8:(69241,30),7:(299855,23),6:(289752,15)}[k]
 for mask in map(int,A[:n]):
  H=mask.bit_length()-1
  if H>=L:continue
  orig=tuple(j for j in range(H+1) if mask>>j&1)
  for S in (orig,tuple(H-j for j in orig)):
   for sc in range(1,(L-1)//H+1):B.add(sum(1<<(sc*j) for j in S))
 B=np.array(sorted(B),dtype=np.uint64)
 assert len(B)=={10:4,9:4164,8:138472,7:599742,6:580966}[k]
 pref_lengths[k]=len(B)
 B_sha=sha256(B.astype('<u8').tobytes()).hexdigest()
 assert B_sha=={6:"7afe1511078631e2db5054790886430edadc1013ff9f5f027778972a7612bac6",7:"4e4c0f71c37cf64a3f1215df46d30feedca00d916da32c9a34db7e9f839c0e5c",8:"8782f47ec5e8fd474783f39c71b4ea3b83035a7bad4361c2479f8e9e43cec02d",9:"0124a36411096688c1fc66c0c8c40d6f8f91877ce987dd37c811e986a3dd3538",10:"d5c864164774b2a13f3b7aa3d1e36e2311498e265d20b69ac8c449ec000d18d0"}[k]
 chunks = [(0,len(B))] if run_mode or len(B)<2048 else [(len(B)*j//16,len(B)*j//16+128) for j in range(16)]
 if run_mode and not want_range:
  j=shard_bounds[k]; assert j[0]==0 and j[-1]==len(B)
  chunks=list(zip(j,j[1:]))
 if want_range:
  assert 0<=l0<h0<=len(B)
  chunks=[(l0,h0)]
 for shard_no,(lo,hi) in enumerate(chunks):
  if resume and k==7 and hi<=299871:continue
  o=(ctypes.c_uint64*48)(); w=(ctypes.c_int*48)(); g=(ctypes.c_uint64*4)()
  t=time.time();r=d.finish_profiles(B.ctypes.data,len(B),L,target,60_000_000 if run_mode else 400_000,o,w,lo,hi,g)
  print(json.dumps(dict(cap=N,target=target,k=k,mode='full' if run_mode else 'pilot',prefixes=len(B),prefixSHA=B_sha,lo=lo,hi=hi,status=r,stats=list(g),depths=list(o)[:target],witness=list(w)[:target] if r==1 else None,seconds=time.time()-t)),flush=True)
  if r==1:sys.exit(10)  # literal combinatorial survivor, not an arithmetic counterexample
  if r!=0:sys.exit(11)  # node ceiling: do not count the interrupted range
  assert g[0]+g[1]==hi-lo
  if run_mode and not want_range:
   assert g[3]=={"10:0:4":183,"9:0:4164":374435,"8:0:138472":17372060,"7:0:37483":18297428,"7:37483:187419":45660300,"7:187419:299871":27651116,"7:299871:449806":27800956,"7:449806:599742":21586466,"6:0:36310":13704148,"6:36310:108931":15383852,"6:108931:254172":18956527,"6:254172:580966":22606829}[f'{k}:{lo}:{hi}']
  n_complete+=hi-lo
if run_mode and '--range' not in sys.argv:
 assert n_complete==(880837 if resume else sum(pref_lengths.values()))
 print('COMPLETE N145 remaining shards, combine with frozen earlier rows' if resume else 'COMPLETE N145 generic branch: no size-20 set',flush=True)
else:
 print('PARTIAL ONLY: covered',n_complete,'prefixes',flush=True)
