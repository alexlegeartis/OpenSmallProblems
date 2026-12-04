C="#include <stdint.h>\n#include <stddef.h>\n#include <stdlib.h>\n#include <stdio.h>\n#include <time.h>\n#ifndef N\n#define N 92\n#endif\n#define W ((N+63)/64)\ntypedef uint64_t U;\ntypedef struct {U x[W];} M;\nstatic M* D;\nstatic int seq[48],ans[48],goal,stop;\nstatic const int minspan[12]={0,0,1,2,3,10,15,23,30,41,48,52};\nstatic uint64_t tick,nodes[48],limit;\nstatic inline int gc(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}\nstatic inline int ix(int i,int j,int k){return i+j*(j-1)/2+k*(k-1)*(k-2)/6;}\nstatic inline int pop(M A){int t=0;for(int w=0;w<W;w++)t+=__builtin_popcountll(A.x[w]);return t;}\nstatic inline int any(M A){for(int w=0;w<W;w++)if(A.x[w])return 1;return 0;}\nstatic inline int low(M A){for(int w=0;w<W;w++)if(A.x[w])return (w<<6)+__builtin_ctzll(A.x[w]);return N;}\nstatic inline void rem(M* A,int j){A->x[j>>6]&=~(1ull<<(j&63));}\nstatic inline void set(M* A,int j){A->x[j>>6]|=1ull<<(j&63);}\nstatic inline void clear(M* A,int x){\n int k=x>>6; if(k>=W){for(int w=0;w<W;w++)A->x[w]=0;return;}\n for(int w=0;w<k;w++)A->x[w]=0;\n if(x&63)A->x[k]&=~((1ull<<(x&63))-1);\n}\nstatic inline void out(M* A,int i,int j,int k,int l){\n M B=D[ix(j-i,k-i,l-i)];int q=i>>6,r=i&63;\n for(int w=q;w<W;w++){U t=B.x[w-q]<<r;if(r&&w>q)t|=B.x[w-q-1]>>(64-r);A->x[w]&=~t;}\n}\nstatic inline int span_lower(const int* Z,int s){\n int lower=0;\n for(int t=2;t<=s+1&&t<=11;t++){int y=Z[s+1-t]+minspan[t];if(y>lower)lower=y;}\n return lower;\n}\n// Earliest-fit maximizes the number allowed by consecutive-window cap constraints.\nstatic inline int dense_possible(int s,M P){\n int Z[48];for(int j=0;j<s;j++)Z[j]=seq[j];\n while(s<goal){\n  clear(&P,span_lower(Z,s));\n  if(pop(P)<goal-s)return 0;\n  int x=low(P);if(x>=N)return 0;\n  Z[s++]=x;rem(&P,x);\n }\n return 1;\n}\nint init(const unsigned char *bad){\n D=calloc(N*(N-1)*(N-2)/6,sizeof(M));if(!D)return 0;\n for(int i=1;i<N-3;i++)for(int j=i+1;j<N-2;j++)for(int k=j+1;k<N-1;k++){\n  M T={{0}};int g=gc(gc(i,j),k);\n  for(int l=k+1;l<N;l++){int q=gc(g,l),L=l/q;\n   if(L<=51&&bad[((i/q*52+j/q)*52+k/q)*52+L])set(&T,l);\n  }\n  D[ix(i,j,k)]=T;\n }\n return 1;\n}\nstatic int rec(int n,M P){\n nodes[n]++;if(++tick>=limit){stop=1;return 0;}\n if(n>=4&&n+pop(P)<goal)return 0;\n if(n+1<goal&&n>=4&&!dense_possible(n,P))return 0;\n clear(&P,span_lower(seq,n));\n int left=pop(P);\n while(left-->=goal-n){\n  int x=low(P);rem(&P,x);seq[n]=x;\n  if(n+1==goal){for(int r=0;r<goal;r++)ans[r]=seq[r];return 1;}\n  M T=P;\n  for(int c=2;c<n;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++){\n   out(&T,seq[a],seq[b],seq[c],x);\n  }\n  if(n+1+pop(T)<goal)continue;\n  if(rec(n+1,T))return 1;\n  if(stop)return 0;\n }\n return 0;\n}\nint solve(int m,U cap,U *result,int *solution,int a0,int a1){\n goal=m;limit=cap;tick=0;stop=0;seq[0]=0;\n for(int i=0;i<48;i++)nodes[i]=0;\n int r=0;\n for(int x=a0;x<=a1&&x<N&&!stop&&!r;x++){\n  M P={{0}};seq[1]=x;\n  for(int y=x+1;y<N;y++)set(&P,y);\n  r=rec(2,P);\n }\n for(int j=0;j<48;j++)result[j]=nodes[j];\n if(r)for(int j=0;j<goal;j++)solution[j]=ans[j];\n return r?1:stop?-1:0;\n}\nint filter_profiles(U *a,int len,const unsigned char* bad,int *min_out){\n int n=0;*min_out=99;\n for(int i=0;i<len;i++){\n  int p[16],r=0;\n  U b=a[i];for(;b;b&=b-1)p[r++]=__builtin_ctzll(b);\n  int no=0;\n  for(int A=0;A<r-4&&!no;A++)for(int B=A+1;B<r-3&&!no;B++)\n   for(int C=B+1;C<r-2&&!no;C++)for(int D0=C+1;D0<r-1&&!no;D0++){\n    int i=p[B]-p[A],j=p[C]-p[A],k=p[D0]-p[A],g=gc(gc(i,j),k);\n    for(int E=D0+1;E<r;E++){\n     int h=p[E]-p[A],d=gc(g,h);\n     if(bad[((i/d*52+j/d)*52+k/d)*52+h/d]){no=1;break;}\n    }\n   }\n  if(!no){a[n++]=a[i];if(p[r-1]<*min_out)*min_out=p[r-1];}\n }\n return n;\n}\nint finish_profiles(const U *profiles,int len,int L,int m,U cap,U* result,int* solution,int l_idx,int r_idx,U* counters){\n goal=m;limit=cap;tick=0;stop=0;\n for(int j=0;j<48;j++)nodes[j]=0;\n U done=0,skipped=0,passes=0;\n int r=0;\n for(int i=l_idx;i<r_idx&&i<len&&!stop&&!r;i++){\n  U profile=profiles[i];if(!profile||(profile&1)==0)return -2;\n  int k=0;\n  for(;profile;profile&=profile-1)seq[k++]=__builtin_ctzll(profile);\n  if(seq[k-1]>=L){skipped++;continue;}\n  M P={{0}};for(int j=L;j<N;j++)set(&P,j);\n  for(int d=3;d<k;d++)for(int c=2;c<d;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++)\n   out(&P,seq[a],seq[b],seq[c],seq[d]);\n  if(dense_possible(k,P)){passes++;r=rec(k,P);}\n  done++;\n }\n counters[0]=done;counters[1]=skipped;counters[2]=passes;counters[3]=tick;\n for(int j=0;j<48;j++)result[j]=nodes[j];\n if(r)for(int j=0;j<goal;j++)solution[j]=ans[j];\n return r?1:stop?-1:0;\n}"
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

models=[]; complete_count=0; n_nonconstant=0
for line in src.splitlines():
 if ', true,' not in line:continue
 m=re.fullmatch(r'<(\d+),\s*\{([^}]*)\},\s*true,\s*<(.*)>>,?\s*',line)
 assert m, line
 I=tuple(map(int,re.findall(r'\d+',m[2])))
 H=I[-1]; assert len(I)==5 and I[0]==0 and H<=51 and gcd(*I[1:])==1
 assert int(m[1])==sum(1<<j for j in I)
 assert int(m[1])<=sum(1<<(H-j) for j in I)
 U=set(); const=False
 for t in re.findall(r'\[([^]]*)\]',m[3]):
  T=tuple(map(int,t.split(',')))
  assert len(T)==5 and all(v>=0 and isqrt(v)**2==v for v in T)
  delta=T[-1]-T[0]
  assert all((v-T[0])*H==delta*j for j,v in zip(I,T))
  if delta: U.add((H,T[0],delta))
  else:
   assert T==(1,1,1,1,1)
   const=True
 assert const
 complete_count+=1
 n_nonconstant+=bool(U)
 models.extend(U)
assert (complete_count,n_nonconstant,len(models))==(26589,424,425)
caps=((92,15),(100,16),(117,17),(126,18),(145,19),(155,20),(176,21),(187,22),(210,23),(222,24))
for N,cap in caps:
 best=0; model_dilation=0
 for H,z0,delta in models:
  for dilation in range(1,(N-1)//H+1):
   den=H*dilation; R=N-1-den; A=den*z0; hits=[]
   for j in range(-R,N):
    z=(A+delta*j)*den
    if z>=0 and isqrt(z)**2==z:hits.append(j)
   model_dilation+=1
   l=0
   for j,h in enumerate(hits):
    while h-hits[l]>=N:l+=1
    best=max(best,j-l+1)
 print('classified',N,best,model_dilation,flush=True)
 assert best==cap


# The verified short-span tables bound how many positions fit in each half.
expected={5:(84749,10),6:(289752,15),7:(299855,23),8:(69241,30),
          9:(2082,41),10:(2,48),11:(0,99),12:(0,99)}
D=native(C,92); assert D.init(bad.ctypes.data)
for k in range(5,13):
 A=warm[k]; mp=ctypes.c_int()
 h=D.filter_profiles(A.ctypes.data,len(A),bad.ctypes.data,ctypes.byref(mp))
 warm[k]=A[:h].copy()
 assert (h,mp.value)==expected[k],(k,h,mp.value)
 if k==10:
  print('generic TB10', [tuple(j for j in range(52) if int(b)>>j&1) for b in warm[k]],flush=True)

checks={
 (92,44,16):{7:(117741,1138058),8:(12576,181206),9:(90,576)},
 (100,50,17):{7:(423790,1236627),8:(84847,1208740),9:(2102,21412),10:(2,2)},
}
for (N,left,target),expected_counts in checks.items():
 d=D if N==92 else native(C,N)
 if N!=92: assert d.init(bad.ctypes.data)
 total=0
 for k,(expected_prefixes,expected_nodes) in sorted(expected_counts.items()):
  masks=set()
  for raw in warm[k]:
   b=int(raw); H=b.bit_length()-1
   if H>=left:continue
   shape=tuple(j for j in range(H+1) if b>>j&1)
   for reflected in (shape,tuple(H-j for j in shape)):
    for dilation in range(1,(left-1)//H+1):
     masks.add(sum(1<<(dilation*j) for j in reflected))
  masks=np.array(sorted(masks),dtype=np.uint64)
  visits=(ctypes.c_uint64*48)(); witness=(ctypes.c_int*48)(); counts=(ctypes.c_uint64*4)()
  r=d.finish_profiles(masks.ctypes.data,len(masks),left,target,8_000_000,
                      visits,witness,0,len(masks),counts)
  assert r==0 and counts[0]==len(masks) and counts[1]==0,(N,k,r,list(counts),list(witness))
  assert (len(masks),counts[3])==(expected_prefixes,expected_nodes),(N,k,list(counts))
  row={'length':N,'target':target,'left_size':k,'prefixes':len(masks),
       'sha256_prefixes':sha256(masks.astype('<u8').tobytes()).hexdigest(),
       'search_nodes':counts[3],'survivors':0}
  total+=counts[3]
  print(json.dumps(row),flush=True)
 print('COMPLETE',N,'target',target,'nodes',total,'survivors 0',flush=True)
