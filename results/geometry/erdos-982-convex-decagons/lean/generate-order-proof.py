from itertools import combinations
import os
case=int(os.environ.get('CAP_CASE','0'))
n=10
caps=([[0,1,2,3,4],[4,5,6,7,8],[8,9,0]] if case==0
      else [[0,1,2,3,4],[4,5,6,7],[7,8,9,0]])
x=lambda a,b: 'd'+''.join(map(str,sorted([a,b])))
P=list(combinations(range(n),2))
expr=[]
for c in caps:
 for i,j,k in combinations(c,3):
  expr += [f'{x(i,j)} < {x(i,k)}',f'{x(j,k)} < {x(i,k)}']
for pin,ref in ([(0,[1,2,3,4]),(4,[3,2,1,0]),(8,[7,6,5,4])] if case==0 else [(0,[1,2,3,4]),(4,[3,2,1,0])]):
 for i in range(n):
  if i!=pin and i not in ref:
   expr += [' ∨ '.join(f'{x(pin,i)} = {x(pin,j)}' for j in ref)]
for pin in range(n):
 for seq in combinations([i for i in range(n) if i!=pin],5):
  expr += [' ∨ '.join(f'{x(pin,j)} = {x(pin,k)}' for j,k in combinations(seq,2))]
for j,k in P:
 for arc in ([i for i in range(n) if j<i<k], [i for i in range(n) if i<j or k<i]):
  for a,b in combinations(arc,2):
   expr += [f'¬({x(a,j)} = {x(a,k)} ∧ {x(b,j)} = {x(b,k)})']
for i,j,k,l in combinations(range(n),4):
 for c,d in [(x(i,j),x(k,l)),(x(i,l),x(j,k))]:
  a,b=x(i,k),x(j,l)
  expr += [f'¬({a} ≤ {c} ∧ {b} ≤ {d})',f'¬({a} ≤ {d} ∧ {b} ≤ {c})',
   f'{a} = {c} → {d} < {b}',f'{a} = {d} → {c} < {b}',
   f'{b} = {c} → {d} < {a}',f'{b} = {d} → {c} < {a}']
core = list(range(len(expr))) if not os.environ.get('CORE') else list(map(int,open(os.environ['CORE']).read().split()))
import re,subprocess,sys
solver=sys.argv[1]
edges=sorted({v for j in core for v in re.findall(r'd\d\d',expr[j])})
ids={}; sym={}; cls=[]; src=[]
def var(op,a,b):
  if op=='=':a,b=sorted((a,b))
  k=(op,a,b)
  if k not in ids:
    ids[k]=len(ids)+1; sym[ids[k]]=k
  return ids[k]
def le(a,b):return var('≤',a,b)
def eq(a,b):return var('=',a,b)
def add(c,p):
  c=list(dict.fromkeys(c))
  if any(-i in c for i in c):return
  cls.append(c);src.append(p)
def atom(s):
  a,o,b=s.split()
  return eq(a,b) if o=='=' else le(a,b) if o=='≤' else -le(b,a)
for j in core:
  s=expr[j]
  if s.startswith('¬('):c=[-atom(v) for v in s[2:-1].split(' ∧ ')]
  elif ' → ' in s:
    a,b=s.split(' → ');c=[-atom(a),atom(b)]
  else:c=[atom(v) for v in s.split(' ∨ ')]
  add(c,('base',j))
eq_pairs=[(a,b) for op,a,b in list(ids) if op=='=']
for a,b in eq_pairs:
  e=eq(a,b); u=le(a,b);v=le(b,a)
  add([-e,u],('eqLe',a,b,0));add([-e,v],('eqLe',a,b,1));add([-u,-v,e],('leEq',a,b))
from itertools import permutations,combinations
for a,b in combinations(edges,2):add([le(a,b),le(b,a)],('total',a,b))
for a,b,c in permutations(edges,3):add([-le(a,b),-le(b,c),le(a,c)],('trans',a,b,c))
cnf='p cnf '+str(len(ids))+' '+str(len(cls))+'\n'+'\n'.join(' '.join(map(str,c))+' 0' for c in cls)+'\n'
p=subprocess.run([solver,'-q','--lrat','--no-binary','-','-'],input=cnf,text=True,capture_output=True,timeout=60)
assert p.returncode==20,p.returncode
hist={};roots=[]
for line in p.stdout.splitlines():
  L=line.split()
  if not L or not L[0].isdigit() or L[1]=='d':continue
  L=list(map(int,L)); n=L[0]; k=L.index(0);hist[n]=(L[1:k],L[k+1:-1])
  if k==1:roots.append(n)
assert roots
todo=[roots[-1]]; needs=set()
while todo:
 n=todo.pop()
 if n in needs:continue
 needs.add(n)
 if n in hist:todo+=list(map(abs,hist[n][1]))
depth={}; counts=[0,0]
for n in sorted(needs):
 if n not in hist:depth[n]=0
 else:
  ls=hist[n][1];depth[n]=1+max(depth[abs(i)] for i in ls);counts[0]+=1;counts[1]+=any(i<0 for i in ls)
if len(sys.argv)==2: print('stats',len(edges),len(ids),len(cls),len(needs),counts,depth[roots[-1]],max(len(hist[n][1]) for n in needs if n in hist))


if os.environ.get('SAVECORE'): open(os.environ['SAVECORE'],'w').write(' '.join(str(j) for j in sorted({src[k-1][1] for k in needs if k not in hist and src[k-1][0]=='base'})))
assert counts[1]==0
def fmt_lit(l):
 op,a,b=sym[abs(l)]
 p=f'{a} {op} {b}'
 return p if l>0 else f'¬({p})'
def fmt_clause(c):
 return ' ∨ '.join(map(fmt_lit,c)) or 'False'
def inject(c,j,name):
 a=name if j==len(c)-1 else f'Or.inl {name}'
 for _ in range(j):a=f'Or.inr ({a})'
 return a
def neg_action(l,opp,h):
 return f'{opp} {h}' if l>0 else f'{h} {opp}'
def replay(n):
 lits, hints=hist[n];out=[]
 un={}
 if lits:
  out.append(f'  have C{n} : {fmt_clause(lits)} := by')
  out.append('    apply Classical.byContradiction\n    intro hN')
  for j,l in enumerate(lits):
   v=f'N{j}'; dis=inject(lits,j,'h')
   anti=f'fun h => hN ({dis})'
   out.append(f'    have {v} : {fmt_lit(-l)} := '+(anti if l>0 else f'Classical.not_not.mp ({anti})'))
   un[-l]=v
 else:out.append(f'  have C{n} : False := by')
 for k,u in enumerate(hints):
  co=hist[u][0] if u in hist else cls[u-1]
  if any(l in un for l in co):continue
  waiting=[l for l in co if -l not in un]
  assert len(waiting)<=1,(n,u,waiting)
  if waiting and not co:raise AssertionError('empty')
  vv=f'U{k}'
  if waiting:
   lu=waiting[0]
   if len(co)==1:out.append(f'    have {vv} : {fmt_lit(lu)} := C{u}')
   else:out.append(f'    have {vv} : {fmt_lit(lu)} := by')
   un[lu]=vv
  ind='      ' if waiting else '    '
  if len(co)>1:
   out.append(f'{ind}rcases C{u} with '+' | '.join('H' for _ in co))
   for l in co:
    out.append(ind+'· '+('exact H' if l in waiting else f'exact ({neg_action(l,un[-l],"H")}).elim'))
  elif not waiting:
   out.append(ind+('exact C'+str(u) if not co else 'exact '+neg_action(co[0],un[-co[0]],f'C{u}')))
  if not waiting:break
 else:raise AssertionError(('no contradiction',n))
 return '\n'.join(out)
def proof_input(n):
 c=cls[n-1];p=src[n-1]
 kind,*a=p
 if kind=='base':
  j=a[0]; E=expr[j]
  # Abstract local proof from the single premise; normalize negative orders.
  return f'  have C{n} : {fmt_clause(c)} := (show ({E}) → ({fmt_clause(c)}) from by\n    simp only [not_le]\n    tauto) h{j}'
 if kind=='total':
  return f'  have C{n} : {fmt_clause(c)} := le_total _ _'
 if kind=='trans':
  A,B,C=a
  return f'  have C{n} : {fmt_clause(c)} := by\n    by_cases h1 : {A} ≤ {B}\n    · by_cases h2 : {B} ≤ {C}\n      · exact Or.inr (Or.inr (h1.trans h2))\n      · exact Or.inr (Or.inl h2)\n    · exact Or.inl h1'
 if kind=='leEq':
  A,B=a
  return f'  have C{n} : {fmt_clause(c)} := by\n    by_cases h1 : {A} ≤ {B}\n    · by_cases h2 : {B} ≤ {A}\n      · exact Or.inr (Or.inr (le_antisymm h1 h2))\n      · exact Or.inr (Or.inl h2)\n    · exact Or.inl h1'
 if kind=='eqLe':
  A,B,k=a
  return f'  have C{n} : {fmt_clause(c)} := by\n    by_cases h : {A} = {B}\n    · exact Or.inr (h ▸ le_rfl)\n    · exact Or.inl h'
 raise AssertionError(p)

def proof_of_clause(n):
 if n not in hist:return proof_input(n)
 return replay(n)
def bind(ln):
 return ln[2:] if ln.startswith('  ') else ln
if len(sys.argv)>2 and sys.argv[2]=='lean':
 print('import Mathlib.Tactic.Tauto\nimport Mathlib.Order.Basic')
 print('namespace OSP.Decagon')
 print('set_option maxRecDepth 12000\nset_option maxHeartbeats 2000000')
 print('set_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false')
 args=' '.join(x(*p) for p in P)
 fullcontext='{α : Type*} [LinearOrder α] ('+args+' : α)'
 ps={}; callargs={}
 for n in sorted(needs):
  dd=proof_of_clause(n)
  extra = expr[src[n-1][1]] if n not in hist and src[n-1][0]=='base' else ''
  if n in hist: extra += ' '.join(fmt_clause(hist[u][0] if u in hist else cls[u-1]) for u in hist[n][1])
  callargs[n]=' '.join(sorted(set(re.findall(r'd\d\d',dd+' '+extra))))
  context='{α : Type*} [LinearOrder α] ('+callargs[n]+' : α)'
  if n in hist:
   cc=hist[n][0]
   hh=sorted(set(hist[n][1]))
   ps[n]=hh
   C=' '.join(f'(C{u} : {fmt_clause(hist[u][0] if u in hist else cls[u-1])})' for u in hh)
   print(f'private theorem proofC{n} {context} {C} : {fmt_clause(cc)} := by\n  classical')
   print('\n'.join(bind(z) for z in dd.splitlines()[1:]))
  else:
   p=src[n-1]
   C=f'(h{p[1]} : {expr[p[1]]})' if p[0]=='base' else ''
   print(f'private theorem proofC{n} {context} {C} : {fmt_clause(cls[n-1])} := by\n  classical')
   if ' := by' in dd.splitlines()[0]: print('\n'.join(bind(z) for z in dd.splitlines()[1:]))
   else:
    h=dd.split(' := ',1)[1].replace('simp only [not_le]','try simp only [not_and_or, not_le, eq_comm]')
    print('  exact '+h)
 print(f'theorem noDecagonOrders{case} {fullcontext}')
 for i in core:print(f'  (h{i} : {expr[i]})')
 print('  : False := by')
 for n in sorted(needs):
  tail=(' '.join(f'C{u}' for u in ps[n])) if n in hist else (f'h{src[n-1][1]}' if src[n-1][0]=='base' else '')
  print(f'  have C{n} := proofC{n} {callargs[n]} {tail}')
 print(f'  exact C{roots[-1]}')
 print(f'#print axioms noDecagonOrders{case}\nend OSP.Decagon')
