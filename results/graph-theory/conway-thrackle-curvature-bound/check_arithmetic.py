from fractions import Fraction as F

# The nonregular 12-face costs: use half a unit of slack paid per midpoint.
for o,z in enumerate((0,2,2,4,4,6)):
    u=F(2)-F(o,4)
    s0=9*u-12+z
    assert s0>0 and u<=6*s0
    assert F(3,2)<=6*F(1,2)
# Four-run Euler bound: b=3 forces t odd, so t<=9, and b>=4 is immediate.
assert max(t for t in range(11) if (t-3)%2==0)==9
# Missing types 1,2,3 spend separately: midpoint, high vertex, face corner.
assert F(3,2)<=6*F(1,2)
assert F(3,2)==6*F(1,4)
# All 14-face local extremes: the exceptional (2,4) or u>=23/12.
assert F(5,3)+F(3,2)*4==F(23,3)<6*(9*F(5,3)-14+2)
assert (F(23,12)+F(3,2)*7)/(9*F(23,12)-14)==F(149,39)<6
# The last two checks extend by monotonicity in d or u as in the proof.
assert 2 <= 6*(9*2-16)
assert F(13,12)*18-3==F(11,6)*(2*18-27)
assert F(13,12)<F(11,6)*2

assert 9*6-1==53
assert F(87*53-3,70*53-2)==F(128,103)
assert F(90*53,70*53-2)==F(265,206)
assert F(87,70)-F(128,103)==F(1,7210)
assert F(265,206)-F(90,70)==F(5,7210)
assert F(265,206)/(F(128,103)-F(6,5))==F(1325,44)
for k,n,old,new in [(1,100,123,122),(2,130,159,158),(1,10_000,12_427,12_425)]:
    assert (87*n-90*k)//70==old
    assert (256*n-265*k)//206==new
print("PASS exact arithmetic; structural proof and computer-assisted inputs appear in the article")
