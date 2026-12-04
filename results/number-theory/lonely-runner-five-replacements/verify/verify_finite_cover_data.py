"""Independent exact check of the recorded finite-cover input and case coverage."""
from fractions import Fraction
from pathlib import Path
from math import comb
import hashlib,json

p=Path(__file__).resolve().parent
meta=json.loads((p/'five_changes_times_0.json').read_text())
data=(p/'five_changes_incidence_0.txt').read_bytes()
assert hashlib.sha256(data).hexdigest()==meta['incidence_sha256']
rows=data.decode().splitlines()
n,maxv,nt,nw=map(int,rows[0].split())
assert (n,maxv,nt)==(15,256,379)
assert len(rows)==maxv+1 and nw==(nt+63)//64
times=[Fraction(t) for t in meta['rational_test_times']]
assert len(times)==nt and len(set(times))==nt
assert all(0<t<=Fraction(1,2) for t in times)
checked=0
for speed,row in enumerate(rows[1:],1):
    words=[int(x,16) for x in row.split()]
    assert len(words)==nw
    for j,t in enumerate(times):
        x=speed*t
        fractional_part=x-(x.numerator//x.denominator)
        dist=min(fractional_part,1-fractional_part)
        expected=dist<Fraction(1,n+1)
        actual=bool((words[j//64]>>(j%64))&1)
        assert actual==expected,(speed,t,actual,expected)
        checked+=1
    assert words[-1]>>(nt%64 or 64)==0
run=json.loads((p/'five_changes_run_0.json').read_text())
assert run['status']=='exhaustive_no_finite_cover'
expected={mask for mask in range(1<<n) if mask.bit_count()<=5}
got=run['verified_deletion_masks']
assert len(got)==len(set(got))==len(expected)==4944
assert set(got)==expected
assert run['deletion_sets_checked']==len(expected)
result={'exact_incidence_bits_checked':checked,'all_bits_correct':True,
        'all_required_deletion_masks_present_once':True,
        'deletion_masks':len(expected),
        'distinct_speed_sets_in_family':sum(comb(15,k)*comb(241,k) for k in range(6)),
        'source_sha256':hashlib.sha256((p/'finite_cover.cpp').read_bytes()).hexdigest(),
        'incidence_sha256':meta['incidence_sha256']}
(p/'finite_cover_data_audit.json').write_text(json.dumps(result,indent=2))
print(json.dumps(result))
