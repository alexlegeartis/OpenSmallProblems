"""Use complete published five-point solution lists to exclude larger patterns.

No numerical square tests or new Diophantine computations are used.
"""
import ast, itertools, json, re, sys
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

BASE=Path(__file__).resolve().parent
known={}
for line in (BASE/'gjx_data'/'5tuples_output.m').read_text().splitlines():
    m=re.fullmatch(r'<(\d+), \{([^}]+)\}, true, <(.*)>>,?',line.strip())
    if not m:continue
    mask=int(m[1]); I=tuple(map(int,m[2].split(',')))
    assert mask==sum(1<<i for i in I)
    points=[tuple(ast.literal_eval(s)) for s in re.findall(r'\[[^\]]+\]',m[3])]
    options=[]
    for P in points:
        assert len(P)==len(I)==5 and all(x>=0 and isqrt(x)**2==x for x in P)
        q=Fraction(P[1]-P[0],I[1]-I[0]);a=Fraction(P[0])-q*I[0]
        assert all(a+q*i==x for i,x in zip(I,P))
        if q:options.append((a,q))
    known[mask]=options

def square(x):
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator

def certificate(I):
    for J in itertools.combinations(I,5):
        g=0
        for j in J:g=gcd(g,j-J[0])
        K=tuple((j-J[0])//g for j in J);H=K[-1]
        if H>51:continue
        forward=sum(1<<j for j in K);reverse=sum(1<<(H-j) for j in K)
        reflected=reverse<forward;mask=min(forward,reverse)
        if mask not in known:continue
        failures=[]
        for a,q in known[mask]:
            for i in I:
                n=Fraction((J[-1]-i) if reflected else (i-J[0]),g)
                value=a+q*n
                if not square(value):
                    failures.append({'a':str(a),'q':str(q),'index':i,'value':str(value)})
                    break
            else:break
        else:
            return {'five_subset':J,'canonical_mask':mask,'reflected':reflected,'gcd':g,'failures':failures}
    return None

if __name__=='__main__':
    for arg in sys.argv[1:]:
        N,target=map(int,arg.split(':'))
        source=BASE/f'windows_{N}_{target}.txt'
        patterns=[tuple(map(int,line.split())) for line in source.read_text().splitlines()]
        excluded=[];survivors=[]
        for I in patterns:
            cert=certificate(I)
            if cert is not None:excluded.append({'positions':I,**cert})
            else:survivors.append(I)
        out={'N':N,'target':target,'input_count':len(patterns),'excluded':excluded,'survivors':survivors,'source':'GJ-Xarles official supplement, 5tuples_output.m; true records only'}
        (BASE/f'classified_{N}_{target}.json').write_text(json.dumps(out,indent=2)+'\n')
        print(json.dumps({'N':N,'target':target,'input':len(patterns),'excluded':len(excluded),'remaining':len(survivors),'examples':survivors[:4]}),flush=True)
