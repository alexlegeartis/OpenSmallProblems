from itertools import product, permutations

edges = [(0,2),(0,3),(0,4),(1,2),(1,3)]
paths = [p for p in permutations(range(5)) if all(tuple(sorted((p[i],p[i+1]))) in edges for i in range(4))]
cycles = [p for p in permutations(range(5),4) if all(tuple(sorted((p[i],p[(i+1)%4]))) in edges for i in range(4))]
def bichromatic(p, col, cycle=False):
    return len({col[tuple(sorted((p[i], p[(i+1)%len(p)])))]
                for i in range(len(p) if cycle else len(p)-1)}) <= 2

count=0
for coloring in product(range(3),repeat=5):
    col=dict(zip(edges,coloring))
    if any(set(x)&set(y) and x!=y and col[x]==col[y] for x,y in product(edges,repeat=2)):
        continue
    count+=1
    assert any(bichromatic(p,col) for p in paths) or any(bichromatic(p,col,True) for p in cycles)
assert count==18
print("All 18 proper colorings contain a bichromatic four-edge path or cycle.")

