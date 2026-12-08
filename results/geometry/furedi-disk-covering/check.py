from math import isqrt

N = 1 << 24
N2 = N * N
NUM, DEN = 49, 20
MAX_DEPTH = 64

def ceildiv(a, b):
    return -(-a // b)

def ceilroot(a):
    r = isqrt(a)
    return r if r*r == a else r+1

def unit_cos(a):
    return ceilroot(N2-a*a)

def rect(w, h, x):
    """Sufficient remaining squared-radius total, upper-rounded in units N^-2."""
    w, h = max(w,h), min(w,h)
    assert w >= h > 0 and 0 <= x <= N
    # Januszewski via the inscribed squares.
    y = ceildiv(99*x, 70)
    a = ceildiv(w*(h+y) + h*min(h,y), 2)
    # Fekete et al. Theorem 3.1, or the enclosing square.
    b = (ceildiv(w*w+2*h*h, 4) if 24*w >= 25*h
         else ceildiv(195*w*w, 256))
    # Fekete et al. Lemma 3.3 and Lemma 3.4, padding up the short side
    # (and, if necessary, the long side) to make the radius bound apply.
    t = max(h, ceildiv(27*x,25))
    c = ceildiv(195*t*max(w,t), 256)
    t = max(h, ceildiv(8*x,3))
    d = ceildiv(61*t*max(w,t), 100)
    return min(a,b,c,d)

def leaf(L,U):
    # Output (mode, required weight), with None weight for direct coverage.
    # Eight angular sectors, and the largest disk placed centrally.
    w = max(ceildiv(23*N,30),ceildiv(8*U[1],3))
    h = max(ceildiv(13*N-12*L[0],13),ceildiv(8*U[1],3))
    weight = U[0]**2 + ceildiv(8*61*w*h,100) + 7*U[1]**2
    if DEN*weight < NUM*N2:
        return "annular_sectors", weight

    p,q,r,s = map(unit_cos,L)
    c = ceildiv(p*q-L[0]*L[1],N)
    e = ceildiv(r*s-L[2]*L[3],N)
    cap_heights = ((N,N),(p,N),(c,N),(c,r),(c,e))
    weight = 0
    for j,(a,b) in enumerate(cap_heights):
        x = U[min(j,3)]
        h = a+b
        if h <= 0:
            return "covered_by_caps", None
        # If either cut is past the centre, narrower horizontal span.
        y = max(0,-a,-b)
        w = 2*unit_cos(y)
        budget = weight+rect(w,h,x)
        if DEN*budget < NUM*N2:
            return f"rectangle_after_{j}", budget
        # The next disk covers the full height of a left-hand slice.
        if j < 4 and 2*L[j] >= h:
            dw = isqrt(4*L[j]**2-h*h)
            if dw >= w:
                return "covered_by_shaving", None
            if dw:
                budget = weight + x*x + rect(w-dw,h,U[min(j+1,3)])
                if DEN*budget < NUM*N2:
                    return f"shave_after_{j}", budget
        weight += x*x

def replay():
    # Exact constants used above.
    assert 99**2 > 2*70**2 # sqrt(2) < 99/70.
    assert (2*(25**2*4+24**2))**2 > 7*(4*24**2)**2 # rectangle aspect.
    # Actual comparison (25/27)^4 < sigmahat^2.
    assert 25**4 * 16384**2 < 27**4 * 195**2 * 5257
    # cos(pi/8) >= 12/13 and sin(pi/8) <= 23/60, via half angles.
    assert 2*13**4 > (4*12**2-2*13**2)**2
    assert 2*60**4 > (2*60**2-4*23**2)**2

    stack = [([0]*4,[N]*4,0)]
    visits = num_pruned = depth = 0
    hits = {}
    max_paid = 0
    while stack:
        a,b,d = stack.pop()
        L,U = list(a),list(b)
        # Tighten without losing a nonincreasing radius quadruple.
        for i in (1,2,3):
            U[i] = min(U[i],U[i-1])
        for i in (2,1,0):
            L[i] = max(L[i],L[i+1])
        if any(x>y for x,y in zip(L,U)):
            num_pruned += 1
            continue
        visits += 1
        depth = max(depth,d)
        chk = leaf(L,U)
        if chk is not None:
            mode,budget = chk
            hits[mode] = hits.get(mode,0)+1
            if budget is not None:
                max_paid = max(max_paid,budget)
            continue
        assert d<MAX_DEPTH,(L,U,d)
        j = max(range(4),key=lambda j:U[j]-L[j])
        M = (L[j]+U[j])//2
        assert L[j]<M<U[j],(L,U,d)
        L1,U1 = L.copy(),U.copy()
        L1[j] = U1[j] = M
        stack.append((L1,U,d+1))
        stack.append((L,U1,d+1))

    paid_slack = NUM*N2-DEN*max_paid
    assert paid_slack>0
    assert visits == 2*sum(hits.values())-1-num_pruned
    print("PASS",visits,sum(hits.values()),depth,num_pruned)
    print("modes",sorted(hits.items()))
    print("exact maximum certified budget",f"{max_paid}/{N2}")
    print("exact strict slack",f"{paid_slack}/{DEN*N2}")

if __name__ == "__main__":
    replay()

