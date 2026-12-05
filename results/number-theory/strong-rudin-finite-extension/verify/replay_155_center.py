C="#include <stdint.h>\n#include <stddef.h>\n#include <stdlib.h>\n#include <stdio.h>\n#include <time.h>\n#ifndef N\n#define N 92\n#endif\n#define W ((N+63)/64)\ntypedef uint64_t U;\ntypedef struct {U x[W];} M;\nstatic M* D;\nstatic const unsigned char* E4;\nstatic unsigned char E4scaled[N*N];\nstatic int seq[48],ans[48],goal,stop,right_limit=99;\nstatic const int right_start=N-52;\nstatic const int minspan[26]={0,0,1,2,3,10,15,23,30,41,48,52,53,57,70,77,92,100,117,126,145,146,0,0,0,0};\nstatic uint64_t tick,nodes[48],limit;\nstatic inline int gc(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}\nvoid set_e4(const unsigned char* Q){\n E4=Q;\n for(int u=1;u<N;u++)for(int v=u+1;u+v<N;v++){\n   int d=gc(u,v); E4scaled[u*N+v]=Q[(u/d)*N+v/d];\n }\n}\nstatic inline int ix(int i,int j,int k){return i+j*(j-1)/2+k*(k-1)*(k-2)/6;}\nstatic inline int pop(M A){int t=0;for(int w=0;w<W;w++)t+=__builtin_popcountll(A.x[w]);return t;}\nstatic inline int any(M A){for(int w=0;w<W;w++)if(A.x[w])return 1;return 0;}\nstatic inline int low(M A){for(int w=0;w<W;w++)if(A.x[w])return (w<<6)+__builtin_ctzll(A.x[w]);return N;}\nstatic inline void rem(M* A,int j){A->x[j>>6]&=~(1ull<<(j&63));}\nstatic inline void set(M* A,int j){A->x[j>>6]|=1ull<<(j&63);}\nstatic inline void clear(M* A,int x){\n int k=x>>6; if(k>=W){for(int w=0;w<W;w++)A->x[w]=0;return;}\n for(int w=0;w<k;w++)A->x[w]=0;\n if(x&63)A->x[k]&=~((1ull<<(x&63))-1);\n}\nstatic inline void out(M* A,int i,int j,int k,int l){\n M B=D[ix(j-i,k-i,l-i)];int q=i>>6,r=i&63;\n for(int w=q;w<W;w++){U t=B.x[w-q]<<r;if(r&&w>q)t|=B.x[w-q-1]>>(64-r);A->x[w]&=~t;}\n}\nstatic inline int ob4(int u,int v){return E4scaled[u*N+v];}\nstatic inline void add4(M* T,int n,int x){if(!E4)return;for(int b=1;b<n;b++)for(int a=0;a<b;a++){\n int u=seq[b]-seq[a],v=x-seq[a],y=x+u;if(y<N&&ob4(u,v))rem(T,y);\n}}\n\nstatic int cache_on=0, prefixK=0;\nstatic unsigned char prof_cache_ok[N];\nstatic M prof_cache_mask[N];\nvoid cache_toggle(int x){cache_on=x;}\nstatic inline void cached_drop(M* T,int x){\n if(!prof_cache_ok[x]){\n  M B; for(int w=0;w<W;w++)B.x[w]=~0ull;\n  for(int c=2;c<prefixK;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++)\n    out(&B,seq[a],seq[b],seq[c],x);\n  add4(&B,prefixK,x);\n  prof_cache_mask[x]=B;prof_cache_ok[x]=1;\n }\n for(int w=0;w<W;w++)T->x[w]&=prof_cache_mask[x].x[w];\n}\nstatic inline void add4_tail(M* T,int n,int x,int start){\n if(!E4)return;\n for(int b=start;b<n;b++)for(int a=0;a<b;a++){\n   int u=seq[b]-seq[a],v=x-seq[a],y=x+u;\n   if(y<N&&ob4(u,v))rem(T,y);\n }\n}\n\nstatic inline int span_lower(const int* Z,int s){\n int lower=0;\n for(int t=2;t<=s+1&&t<=25;t++){int y=Z[s+1-t]+minspan[t];if(y>lower)lower=y;}\n if(s==goal-1 && right_limit<goal){int y=Z[s-right_limit]+52;if(y>lower)lower=y;}\n return lower;\n}\n// Earliest-fit maximizes the number allowed by consecutive-window cap constraints.\nstatic inline int dense_possible(int s,M P){\n int Z[48],right=0;for(int j=0;j<s;j++){Z[j]=seq[j];right+=seq[j]>=right_start;}\n if(right>right_limit)return 0;\n while(s<goal){\n  clear(&P,span_lower(Z,s));\n  if(pop(P)<goal-s)return 0;\n  int x=low(P);if(x>=N)return 0;\n  if(x>=right_start&&++right>right_limit)return 0;\n  Z[s++]=x;rem(&P,x);\n }\n return 1;\n}\nint init(const unsigned char *bad){\n D=calloc(N*(N-1)*(N-2)/6,sizeof(M));if(!D)return 0;\n for(int i=1;i<N-3;i++)for(int j=i+1;j<N-2;j++)for(int k=j+1;k<N-1;k++){\n  M T={{0}};int g=gc(gc(i,j),k);\n  for(int l=k+1;l<N;l++){int q=gc(g,l),L=l/q;\n   if(L<=51&&bad[((i/q*52+j/q)*52+k/q)*52+L])set(&T,l);\n  }\n  D[ix(i,j,k)]=T;\n }\n return 1;\n}\n\n// Optional local-frontier lookahead. Its data only encode necessary local\n// conditions; it does not replace the true far/dilation mask updates.\n#define FCAP (1u<<22)\n#define FMASK (FCAP-1)\n#define WIDTH52 ((1ull<<52)-1ull)\n#define FRMAX 8\nstatic U *fk=NULL,*fstate=NULL;\nstatic uint32_t *fi=NULL;\nstatic uint16_t *cost[FRMAX+1];\nstatic uint32_t fn=0,fone=0;\nstatic int fr=0,front_e4=0;\nvoid front_local_e4(int yes){front_e4=yes;}\nstatic inline unsigned fh(U x){\n x^=x>>27;x*=0x9e3779b97f4a7c15ULL;x^=x>>33;\n return (unsigned)x&FMASK;\n}\nstatic inline int fget(U x){\n unsigned i=fh(x);while(fk[i]&&fk[i]!=x)i=(i+1)&FMASK;\n return fk[i]?(int)fi[i]:-1;\n}\nstatic int fadd(U x){\n if(!x||!(x&1)||x>WIDTH52) return 0;\n unsigned i=fh(x);while(fk[i]&&fk[i]!=x)i=(i+1)&FMASK;\n if(fk[i])return 1;\n if(fn>FCAP*2/3)return 0;\n fk[i]=x;fi[i]=fn;fstate[fn++]=x;return 1;\n}\nstatic int flocal(U x){\n if(!front_e4||!E4)return 1;\n int p[12],n=0;\n for(U y=x;y;y&=y-1)p[n++]=__builtin_ctzll(y);\n for(int c=2;c<n;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++){\n   int u=p[b]-p[a],v=p[c]-p[a],j=p[c]+u;\n   if(j<52&&(x>>j&1u)&&ob4(u,v))return 0;\n }\n return 1;\n}\nint init_front(void){\n fk=calloc(FCAP,sizeof(U)); fi=calloc(FCAP,sizeof(uint32_t));\n fstate=calloc(FCAP*2/3+2,sizeof(U));\n if(!fk||!fi||!fstate||!fadd(1))return 0;\n for(int a=1;a<52;a++){\n   U l=1ull|(1ull<<a);if(!fadd(l))return 0;\n   for(int b=a+1;b<52;b++){\n     U m=l|(1ull<<b);if(!fadd(m))return 0;\n     for(int c=b+1;c<52;c++){\n       U x=m|(1ull<<c);if(flocal(x)&&!fadd(x))return 0;\n     }\n   }\n }\n return 1;\n}\nint front_add_profiles(const U* masks,int len,int n){\n if(n<5||n>10)return 0;\n for(int i=0;i<len;i++){\n   U m=masks[i];int h=63-__builtin_clzll(m);\n   if(h<1||h>51)return 0;\n   for(int d=1;d*h<=51;d++){\n      U p=0,q=0;\n      for(U y=m;y;y&=y-1){\n        int j=__builtin_ctzll(y);p|=1ull<<(d*j);q|=1ull<<(d*(h-j));\n      }\n      if(flocal(p)&&!fadd(p))return 0;\n      if(flocal(q)&&!fadd(q))return 0;\n   }\n }\n return 1;\n}\nint front_fill(int rmax){\n if(rmax<1||rmax>FRMAX)return -1;\n int j=fget(1);if(j<0)return -2;fone=(uint32_t)j;\n cost[0]=calloc(fn,sizeof(uint16_t));if(!cost[0])return -3;\n for(int r=1;r<=rmax;r++){\n  cost[r]=malloc(fn*sizeof(uint16_t));if(!cost[r])return -4;\n  for(uint32_t i=0;i<fn;i++){\n   int best=52+cost[r-1][fone];U s=fstate[i];\n   for(int d=1;d<=51&&d+minspan[r]<best;d++){\n    U y=((s<<d)|1ull)&WIDTH52;\n    int k=fget(y);\n    if(k<0)continue;\n    int now=d+cost[r-1][k];if(now<best)best=now;\n   }\n   cost[r][i]=(uint16_t)best;\n  }\n }\n fr=rmax;return (int)fn;\n}\nstatic inline U frontier_mask_at(int n){\n U s=0;int x=seq[n-1];\n for(int i=n-1;i>=0;i--){\n   int d=x-seq[i];if(d>51)break;s|=1ull<<d;\n }\n return s;\n}\nstatic inline int frontier_feasible(int n){\n if(!fr)return 1;\n int x=seq[n-1];U m=frontier_mask_at(n);int i=fget(m);\n if(i<0)return 0; // every admissible local mask is in the exact whitelist\n int t=goal-n,a=t<fr?t:fr;\n if(t>0&&x+cost[a][i]+minspan[t-a+1]>=N)return 0;\n t=goal-right_limit-n;a=t<fr?t:fr;\n if(t>0&&x+cost[a][i]+minspan[t-a+1]>=right_start)return 0;\n return 1;\n}\n\n\nvoid front_toggle(int enabled,int cap){fr=enabled?cap:0;}\n\nstatic int rec(int n,M P){\n nodes[n]++;if(++tick>=limit){stop=1;return 0;}\n if(n>=4&&n+pop(P)<goal)return 0;\n if(n>=4&&!dense_possible(n,P))return 0;\n clear(&P,span_lower(seq,n));\n int left=pop(P);\n while(left-->=goal-n){\n  int x=low(P);rem(&P,x);\n  if(x+minspan[goal-n]>=N)break;\n  if(n<goal-right_limit && x+minspan[goal-right_limit-n]>=right_start)break;\n  seq[n]=x;\n  if(n+1==goal){for(int r=0;r<goal;r++)ans[r]=seq[r];return 1;}\n  if(fr&&!frontier_feasible(n+1))continue;\n  M T=P;\n  if(cache_on&&prefixK>=3)cached_drop(&T,x);\n  if(n+1+pop(T)<goal)continue;\n  const int clow=cache_on&&prefixK>=3?prefixK:2;\n  for(int c=n-1;c>=clow;c--){\n   for(int b=c-1;b>=1;b--)for(int a=b-1;a>=0;a--)out(&T,seq[a],seq[b],seq[c],x);\n   if(n+1+pop(T)<goal)break;\n  }\n  if(n+1+pop(T)<goal)continue;\n  add4_tail(&T,n,x,cache_on&&prefixK>=3?prefixK:1);\n  if(n+1+pop(T)<goal)continue;\n  if(rec(n+1,T))return 1;\n  if(stop)return 0;\n }\n return 0;\n}\nint solve(int m,U cap,U *result,int *solution,int a0,int a1){\n goal=m;limit=cap;tick=0;stop=0;seq[0]=0;\n for(int i=0;i<48;i++)nodes[i]=0;\n int r=0;right_limit=99;prefixK=0;\n for(int x=a0;x<=a1&&x<N&&!stop&&!r;x++){\n  M P={{0}};seq[1]=x;\n  for(int y=x+1;y<N;y++)set(&P,y);\n  r=rec(2,P);\n }\n for(int j=0;j<48;j++)result[j]=nodes[j];\n if(r)for(int j=0;j<goal;j++)solution[j]=ans[j];\n return r?1:stop?-1:0;\n}\nint filter_profiles(U *a,int len,const unsigned char* bad,int *min_out){\n int n=0;*min_out=99;\n for(int i=0;i<len;i++){\n  int p[16],r=0;\n  U b=a[i];for(;b;b&=b-1)p[r++]=__builtin_ctzll(b);\n  int no=0;\n  for(int A=0;A<r-4&&!no;A++)for(int B=A+1;B<r-3&&!no;B++)\n   for(int C=B+1;C<r-2&&!no;C++)for(int D0=C+1;D0<r-1&&!no;D0++){\n    int i=p[B]-p[A],j=p[C]-p[A],k=p[D0]-p[A],g=gc(gc(i,j),k);\n    for(int E=D0+1;E<r;E++){\n     int h=p[E]-p[A],d=gc(g,h);\n     if(bad[((i/d*52+j/d)*52+k/d)*52+h/d]){no=1;break;}\n    }\n   }\n  if(!no){a[n++]=a[i];if(p[r-1]<*min_out)*min_out=p[r-1];}\n }\n return n;\n}\nint finish_profiles(const U *profiles,int len,int L,int m,U cap,U* result,int* solution,int l_idx,int r_idx,U* counters){\n goal=m;limit=cap;tick=0;stop=0;\n for(int j=0;j<48;j++)nodes[j]=0;\n U done=0,skipped=0,passes=0;\n int r=0;\n for(int i=l_idx;i<r_idx&&i<len&&!stop&&!r;i++){\n  U profile=profiles[i];if(!profile||(profile&1)==0)return -2;\n  int k=0;\n  for(;profile;profile&=profile-1)seq[k++]=__builtin_ctzll(profile);\n  if(seq[k-1]>=L){skipped++;continue;}\n  if(E4){int fail=0;for(int c=2;c<k&&!fail;c++)for(int b=1;b<c&&!fail;b++)for(int a=0;a<b;a++){\n   int u=seq[b]-seq[a],v=seq[c]-seq[a],y=seq[c]+u;\n   if(y<L&&(profiles[i]>>y&1)&&ob4(u,v)){fail=1;break;}\n  }if(fail){skipped++;continue;}}\n  M P={{0}};for(int j=L;j<N;j++)set(&P,j);\n  for(int d=3;d<k;d++)for(int c=2;c<d;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++)\n   out(&P,seq[a],seq[b],seq[c],seq[d]);\n  right_limit=k;prefixK=k;\n  if(cache_on)for(int j=0;j<N;j++)prof_cache_ok[j]=0;\n  for(int c=2;c<k;c++)add4(&P,c,seq[c]);\n  if((!fr||frontier_feasible(k))&&dense_possible(k,P)){passes++;r=rec(k,P);}\n  done++;\n }\n counters[0]=done;counters[1]=skipped;counters[2]=passes;counters[3]=tick;\n for(int j=0;j<48;j++)result[j]=nodes[j];\n if(r)for(int j=0;j<goal;j++)solution[j]=ans[j];\n return r?1:stop?-1:0;\n}"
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

N=155; L=52; target=21
C += "\n// Draft: insert after rec() and before Python's compilation step (no native validation yet).\n// Existing constants/types/helpers: N=155, M,U,W,seq,ans,goal,right_limit,prefixK,\n// stop,tick,nodes,limit,minspan,out,ob4,E4,add4,low,rem,set,pop,span_lower,\n// dense_possible,cache_on,prof_cache_ok,rec,clear.\nstatic int c_k, c_leftgoal, c_audit, c_mismatch;\nstatic uint64_t c_audit_checks;\nvoid set_center_audit(int x){c_audit=x;}\nuint64_t center_audit_checks(void){return c_audit_checks;}\nstatic M c_forward[N], c_backward[N];\nstatic unsigned char c_valid[N];\nstatic uint64_t centers_skipped, centers_passed, left_completions;\nstatic const int wing_start=103;\n\nstatic inline int c_has(M A,int i){return (A.x[i>>6]>>(i&63))&1u;}\nstatic inline M all_wing(void){\n M A={{0}};for(int j=wing_start;j<N;j++)set(&A,j);\n return A;\n}\nstatic inline void center_out_existing(M *P,int n){\n for(int d=3;d<n;d++)for(int c=2;c<d;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++)\n  out(P,seq[a],seq[b],seq[c],seq[d]);\n for(int c=2;c<n;c++)add4(P,c,seq[c]);\n}\nstatic inline int internal_e4(int n){\n if(!E4)return 1;\n for(int d=3;d<n;d++)for(int b=1;b<d-1;b++)for(int a=0;a<b;a++){\n  const int u=seq[b]-seq[a],v=seq[d]-seq[b];\n  if(u>=v||!ob4(u,v))continue;\n  for(int c=b+1;c<d;c++)if(seq[c]==seq[d]-u)return 0;\n }\n return 1;\n}\n// In reflected list Z, Z[a]<Z[b]<Z[c]. For actual new left x=N-1-z,\n// earlier fixed positions in actual increasing order are N-1-Z[c], N-1-Z[b], N-1-Z[a].\n// The prospective right fifth position y exceeds all four. Similarly for E4.\nstatic inline void right_on_new_left(M *R,int z,int a0,int n){\n const int x=N-1-z;\n for(int c=(a0>2?a0:2);c<n;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++)\n  out(R,x,N-1-seq[c],N-1-seq[b],N-1-seq[a]);\n if(E4)for(int b=(a0>1?a0:1);b<n;b++)for(int a=0;a<b;a++){\n  int u=N-1-seq[b]-x,v=N-1-seq[a]-x,y=x+u+v;\n  if(y<N&&ob4(u,v))rem(R,y);\n }\n}\nstatic inline void andmask(M *A,M B){for(int w=0;w<W;w++)A->x[w]&=B.x[w];}\n\nstatic inline void two_center_caches(M *L,M *R,int z){\n if(!c_valid[z]){\n  M A={{0}},B={{0}};\n  for(int w=0;w<W;w++) A.x[w]=B.x[w]=~0ull;\n  for(int c=2;c<c_k;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++)\n   out(&A,seq[a],seq[b],seq[c],z);\n  add4(&A,c_k,z);\n  right_on_new_left(&B,z,0,c_k);\n  c_forward[z]=A;c_backward[z]=B;c_valid[z]=1;\n }\n andmask(L,c_forward[z]);andmask(R,c_backward[z]);\n}\n\n\nstatic int compare_actual_R(int n,M got){\n if(!c_audit)return 1;\n M T=all_wing();\n int A[21];for(int i=0;i<n;i++)A[i]=N-1-seq[n-1-i];\n for(int a=0;a<n-3;a++)for(int b=a+1;b<n-2;b++)for(int c=b+1;c<n-1;c++)for(int d=c+1;d<n;d++)\n  out(&T,A[a],A[b],A[c],A[d]);\n if(E4)for(int a=0;a<n-2;a++)for(int b=a+1;b<n-1;b++)for(int c=b+1;c<n;c++){\n  int y=A[b]+A[c]-A[a];\n  if(y>=wing_start&&y<N&&ob4(A[b]-A[a],A[c]-A[a]))rem(&T,y);\n }\n ++c_audit_checks;\n for(int i=0;i<W;i++)if(T.x[i]!=got.x[i]){c_mismatch=1; stop=1; return 0;}\n return 1;\n}\n\nstatic inline int try_right_from_left(int n,M R){\n // Transform full known center and left into ascending unreflected order.\n int saved[21];for(int j=0;j<n;j++)saved[j]=seq[j];\n for(int j=0;j<n;j++)seq[j]=N-1-saved[n-1-j];\n ++left_completions;\n const int old_goal=goal,old_right_limit=right_limit,old_prefixK=prefixK;\n goal=21;right_limit=6;prefixK=n;\n if(cache_on)for(int j=0;j<N;j++)prof_cache_ok[j]=0;\n int r=rec(n,R); // Known exact final minspan and actual-right orientation are checked here.\n goal=old_goal;right_limit=old_right_limit;prefixK=old_prefixK;\n for(int j=0;j<n;j++)seq[j]=saved[j];\n return r;\n}\n\nstatic int seek_left_keep_right(int n,M L,M R){\n ++nodes[n];if(++tick>=limit){stop=1;return 0;}\n if(!c_has(L,N-1)||pop(L)<c_leftgoal-n||pop(R)<21-c_leftgoal)return 0;\n if(!dense_possible(n,L))return 0; // Left has goal=c_leftgoal, right_limit inactive.\n if(n+1==c_leftgoal){\n  const int z=N-1;\n  if(z<span_lower(seq,n))return 0;\n  right_on_new_left(&R,z,0,n); // z is the anchor; reject any R candidate invalid with 0.\n  seq[n]=z;\n  if(!compare_actual_R(n+1,R)||pop(R)<21-c_leftgoal)return 0;\n  return try_right_from_left(n+1,R);\n }\n clear(&L,span_lower(seq,n));\n int count=pop(L);\n while(count-->=c_leftgoal-n){\n  const int z=low(L);\n  if(z>=N-1 || z+minspan[c_leftgoal-n]>=N)break;\n  rem(&L,z);\n  M LP=L,RP=R;\n  two_center_caches(&LP,&RP,z);\n  if(!c_has(LP,N-1)||pop(LP)<c_leftgoal-n-1||(!c_audit&&pop(RP)<21-c_leftgoal))continue;\n  // triples with at least one OLD non-center position have highest reflected index >= c_k.\n  for(int c=c_k;c<n;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++)\n   out(&LP,seq[a],seq[b],seq[c],z);\n  add4_tail(&LP,n,z,c_k);\n  if(!c_has(LP,N-1)||pop(LP)<c_leftgoal-n-1)continue;\n  right_on_new_left(&RP,z,c_k,n);\n  seq[n]=z;\n  if(!compare_actual_R(n+1,RP))return 0;\n  if(pop(RP)<21-c_leftgoal)continue;\n  if(seek_left_keep_right(n+1,LP,RP))return 1;\n  if(stop)return 0;\n }\n return 0;\n}\n\n// Input ordered [3 little-endian uint64 words] for every absolute center mask;\n// the Python generator must verify only certified k9/k10 relative masks in [52,102] are translated.\n// Counters: finished, internal/capacity skips, passed initial gates, left completions, DFS nodes.\nint finish_centers(const M *centers,int len,int lo,int hi,U cap,U *cnt,U *depth,int *witness){\n limit=cap;tick=0;stop=0;prefixK=0;\n centers_skipped=centers_passed=left_completions=c_audit_checks=0;c_mismatch=0;\n for(int j=0;j<48;j++)nodes[j]=0;\n int r=0,finished=0;\n for(int i=lo;i<hi&&i<len&&!stop&&!r;i++){\n  M C=centers[i];\n  c_k=pop(C);if(c_k!=9&&c_k!=10)return -2;\n  for(int j=0;j<c_k;j++){\n   const int x=low(C);\n   if(x<52||x>102)return -2;\n   seq[j]=x;rem(&C,x);\n  }\n  if(!internal_e4(c_k)){++centers_skipped;++finished;continue;}\n  M R=all_wing();center_out_existing(&R,c_k);\n  c_leftgoal=c_k+6;goal=c_leftgoal;right_limit=99;\n  if(pop(R)<21-c_leftgoal){++centers_skipped;++finished;continue;}\n  int saved[12];for(int j=0;j<c_k;j++)saved[j]=seq[j];\n  for(int j=0;j<c_k;j++)seq[j]=N-1-saved[c_k-1-j];\n  if(!compare_actual_R(c_k,R))break;\n  M L=all_wing();center_out_existing(&L,c_k);\n  if(!c_has(L,N-1)||pop(L)<6||!dense_possible(c_k,L)){\n   ++centers_skipped;++finished;continue;\n  }\n  for(int j=0;j<N;j++)c_valid[j]=0;\n  ++centers_passed;\n  r=seek_left_keep_right(c_k,L,R);\n  if(!stop&&!r)++finished;\n }\n cnt[0]=finished;cnt[1]=centers_skipped;cnt[2]=centers_passed;cnt[3]=left_completions;cnt[4]=tick;\n for(int j=0;j<48;j++)depth[j]=nodes[j];\n if(r)for(int j=0;j<21;j++)witness[j]=ans[j];\n return c_mismatch?-3:r?1:stop?-1:0;\n}\n\n"
d=native(C,N); assert d.init(bad.ctypes.data)
E,certificates=quad_table(N)
assert len(certificates)==1253 and sha256(E.tobytes()).hexdigest()=='2e8640956ff53cd2952526b032848a63e3df71c257001482514bf0be3bc789f8'
d.set_e4.argtypes=[ctypes.c_void_p]; d.set_e4(E.ctypes.data)
if '--print-certificates' in sys.argv:
 print('symmetric-rankzero-records',json.dumps(certificates))
run_mode='--full' in sys.argv
pref_lengths={10:4,9:4164,8:138472,7:599742,6:580966}
expect={10:(2,48),9:(2082,41),8:(69241,30),7:(299855,23),6:(289752,15),5:(84749,10)}
expected_sha={
10:'d5c864164774b2a13f3b7aa3d1e36e2311498e265d20b69ac8c449ec000d18d0',
9:'0124a36411096688c1fc66c0c8c40d6f8f91877ce987dd37c811e986a3dd3538',
8:'8782f47ec5e8fd474783f39c71b4ea3b83035a7bad4361c2479f8e9e43cec02d',
7:'4e4c0f71c37cf64a3f1215df46d30feedca00d916da32c9a34db7e9f839c0e5c',
6:'7afe1511078631e2db5054790886430edadc1013ff9f5f027778972a7612bac6'}
want_range='--range' in sys.argv
if want_range:
 a=sys.argv.index('--range'); kk,l0,h0=map(int,sys.argv[a+1:a+4])
 assert kk in pref_lengths and 0<=l0<h0<=pref_lengths[kk]
fR=int(sys.argv[sys.argv.index('--frontier')+1]) if '--frontier' in sys.argv else 0
paired='--paired' in sys.argv
paired_cache='--paired-cache' in sys.argv
assert not paired_cache or not paired
assert not paired or fR>=1
assert 0<=fR<=8
fData={}
def filter_k(k):
 A=warm[k];p=ctypes.c_int()
 n=d.filter_profiles(A.ctypes.data,len(A),bad.ctypes.data,ctypes.byref(p))
 assert (n,p.value)==expect[k]
 return A[:n]

# Draft driver to insert after filter_k() is defined, but before the existing run wrapper.
# C must have its center kernel concatenated BEFORE original d=native(C,N).
if '--center-list' in sys.argv or '--center-range' in sys.argv:
    assert N == 155 and L == 52 and target == 21
    assert sys.byteorder == 'little'
    by_k = {}
    for k in (9, 10):
        B = set()
        for mask in map(int, filter_k(k)):
            h = mask.bit_length()-1
            orig = [j for j in range(h+1) if mask>>j&1]
            for s in (orig, [h-j for j in orig]):
                for sc in range(1,51//h+1):
                    B.add(sum(1<<(sc*j) for j in s))
        C0 = np.array(sorted(B),dtype='<u8')
        assert len(C0) == pref_lengths[k]
        assert sha256(C0.tobytes()).hexdigest() == expected_sha[k]
        by_k[k] = {
            int(b)<<t for b in C0
            for t in range(52, 103-(int(b).bit_length()-1))
        }
    assert len(by_k[9]) <= 41640 and len(by_k[10]) == 6
    rows = [(k,a) for k in (9,10) for a in sorted(by_k[k])]
    assert all(a.bit_count()==k and (a>>52)<<52==a and a.bit_length()<=103 for k,a in rows)
    A = np.array([[(a>>(64*i))&((1<<64)-1) for i in range(3)] for _,a in rows],dtype='<u8')
    C_sha = sha256(A.tobytes()).hexdigest()
    print(json.dumps(dict(kind='N155_k6_center_index',count=len(A),
                          count9=len(by_k[9]),count10=len(by_k[10]),centerSHA=C_sha)),flush=True)
    if '--center-list' in sys.argv: sys.exit(0)
    i=sys.argv.index('--expect-center-sha')
    assert C_sha==sys.argv[i+1]
    i=sys.argv.index('--center-range')
    lo,hi=map(int,sys.argv[i+1:i+3])
    assert 0<=lo<hi<=len(A)
    lim=int(sys.argv[sys.argv.index('--node-limit')+1]) if '--node-limit' in sys.argv else 60_000_000
    assert 0<lim<=60_000_000
    d.cache_toggle.argtypes=[ctypes.c_int]
    d.cache_toggle(1) # Applies only to reused ordinary DFS for the right phase.
    d.finish_centers.argtypes=[ctypes.c_void_p,ctypes.c_int,ctypes.c_int,ctypes.c_int,
                               ctypes.c_uint64,ctypes.c_void_p,ctypes.c_void_p,ctypes.c_void_p]
    d.set_center_audit.argtypes=[ctypes.c_int]
    d.center_audit_checks.restype=ctypes.c_uint64
    d.set_center_audit(int('--center-audit' in sys.argv))
    step=int(sys.argv[sys.argv.index('--center-chunk')+1])
    assert step>0
    total=ticks=audits=0
    for l0 in range(lo,hi,step):
        h0=min(hi,l0+step)
        c=(ctypes.c_uint64*5)(); depths=(ctypes.c_uint64*48)(); w=(ctypes.c_int*21)()
        t=time.monotonic()
        status=d.finish_centers(A.ctypes.data,len(A),l0,h0,lim,c,depths,w)
        print(json.dumps(dict(kind='N155_k6_center_shard',centerSHA=C_sha,lo=l0,hi=h0,
                              status=status,counts=list(c),comparedRightMasks=d.center_audit_checks(),depths=list(depths)[:21],
                              witness=list(w) if status==1 else None,seconds=time.monotonic()-t)),flush=True)
        assert c[4]==sum(depths)
        if status==0:
            assert c[0]==h0-l0 and c[1]+c[2]==h0-l0
        if status!=0: sys.exit(10 if status==1 else 11)
        total += c[0]; ticks += c[4]; audits += d.center_audit_checks()
    assert total==hi-lo
    print(json.dumps(dict(kind='N155_k6_center_batch_closed',lo=lo,hi=hi,centers=total,nodes=ticks,comparedRightMasks=audits,centerSHA=C_sha)),flush=True)
    sys.exit(0)


if fR:
 t=time.monotonic()
 d.front_add_profiles.argtypes=[ctypes.c_void_p,ctypes.c_int,ctypes.c_int]
 d.front_fill.argtypes=[ctypes.c_int]
 d.front_toggle.argtypes=[ctypes.c_int,ctypes.c_int]
 d.front_local_e4.argtypes=[ctypes.c_int]
 d.front_local_e4(int('--frontier-e4' in sys.argv))
 assert d.init_front()
 for k in (5,6,7,8,9,10):
  A=filter_k(k); fData[k]=A
  assert d.front_add_profiles(A.ctypes.data,len(A),k)
 fc=d.front_fill(fR); assert fc>0
 print('local-frontier states',fc,'order',fR,'setup seconds',time.monotonic()-t,flush=True)
d.cache_toggle.argtypes=[ctypes.c_int]
d.cache_toggle(int('--cache' in sys.argv))
node_limit=int(sys.argv[sys.argv.index('--node-limit')+1]) if '--node-limit' in sys.argv else (60_000_000 if run_mode else 400_000)
assert 0<node_limit<=60_000_000
one_block='--k7-tranche' in sys.argv
assert one_block and run_mode and '--cache' in sys.argv and not fR and not paired and not paired_cache and not want_range
completed=[]
n_complete=0
for k in (7,):
 if want_range and k!=kk:continue
 A=fData[k] if fR else filter_k(k)
 B=set()
 for mask in map(int,A):
  H=mask.bit_length()-1
  if H>=L:continue
  orig=tuple(j for j in range(H+1) if mask>>j&1)
  for S in (orig,tuple(H-j for j in orig)):
   for sc in range(1,(L-1)//H+1):B.add(sum(1<<(sc*j) for j in S))
 B=np.array(sorted(B),dtype=np.uint64)
 assert len(B)==pref_lengths[k]
 B_sha=sha256(B.astype('<u8').tobytes()).hexdigest()
 assert B_sha==expected_sha[k]
 if one_block:chunks=[(lo,lo+4096) for lo in range(128,49280,4096)]
 elif want_range:chunks=[(l0,h0)]
 elif run_mode:raise ValueError('full certificates use explicit pinned --range shards')
 elif len(B)<2048:chunks=[(0,len(B))]
 else:chunks=[(len(B)*j//16,len(B)*j//16+128) for j in range(16)]
 for lo,hi in chunks:
  verdicts=[]
  for mode in ([0,1] if (paired or paired_cache) else [int(fR>0)]):
   fUse=mode if paired else int(fR>0)
   cUse=mode if paired_cache else int('--cache' in sys.argv)
   d.cache_toggle(cUse)
   if fR:d.front_toggle(fUse,fR)
   o=(ctypes.c_uint64*48)();w=(ctypes.c_int*48)();g=(ctypes.c_uint64*4)()
   t=time.monotonic();r=d.finish_profiles(B.ctypes.data,len(B),L,target,node_limit,o,w,lo,hi,g)
   print(json.dumps(dict(cap=N,target=target,k=k,mode='full' if run_mode else 'pilot',frontier=(fR if fUse else 0),prefixCache=cUse,prefixes=len(B),prefixSHA=B_sha,lo=lo,hi=hi,status=r,stats=list(g),depths=list(o)[:target],witness=list(w)[:target] if r==1 else None,seconds=time.monotonic()-t)),flush=True)
   if r==1:sys.exit(10)
   if r!=0:sys.exit(11)
   assert g[0]+g[1]==hi-lo
   assert sum(o)==g[3]
   completed.append(dict(lo=lo,hi=hi,status=r,nodes=g[3],nativeSeconds=time.monotonic()-t))
   verdicts.append((tuple(g),tuple(o)))
  if paired_cache: assert len(verdicts)==2 and verdicts[0]==verdicts[1]
  n_complete+=hi-lo
assert n_complete==49152 and len(completed)==12
assert [(r['lo'],r['hi']) for r in completed]==[(lo,lo+4096) for lo in range(128,49280,4096)]
print(json.dumps(dict(result='complete_N155_K7_tranche_only',lo=128,hi=49280,prefixes=n_complete,nodes=sum(r['nodes']for r in completed),prefixSHA=expected_sha[7])),flush=True)






