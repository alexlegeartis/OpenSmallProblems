
const f=(a,b=1)=>[BigInt(a),BigInt(b)], add=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]], sub=(a,b)=>add(a,[-b[0],b[1]]), mul=(a,b)=>[a[0]*b[0],a[1]*b[1]], div=(a,b)=>mul(a,[b[1],b[0]]), sq=a=>mul(a,a), lt=(a,b)=>a[0]*b[1]<b[0]*a[1];let n=0;function ck(a,b,name){if(!lt(a,b))throw Error(name);n++;}
const h=f(672,1000),m=f(85,1000),d0=sq(m),d1=f(1,6),one=f(1);
const cap=d=>sub(sub(one,sq(h)),d),lo0=f(367,1000),hi0=f(368,1000),lo1=f(308,1000),hi1=f(309,1000),Dlo=f(408,1000);
for(let[o,lo,hi]of [[d0,lo0,hi0],[d1,lo1,hi1]]){ck(sq(lo),mul(f(1,4),cap(o)),'E low');ck(mul(f(1,4),cap(o)),sq(hi),'E high');}
const G=(x,y,a,b)=>sub(add(mul(x,y),mul(f(3),mul(a,b))),mul(h,add(a,b)));
ck(f(-82,1000),G(m,m,lo0,lo0),'core corner 1');ck(f(-80,1000),G(m,Dlo,lo0,lo1),'core corner 2');ck(f(37,1000),G(Dlo,Dlo,lo1,lo1),'core corner 3');
ck([-m[0],m[1]],sub(mul(f(2),add(sq(h),d0)),one),'X axis');
ck(sq(f(735,1000)),cap(d0),'Y first slack');ck(cap(d0),sq(f(736,1000)),'X residual norm');
ck(mul(f(189,1000),f(448,1000)),m,'weak c');ck(mul(f(14,100),f(448,1000)),f(63,1000),'weak d');
ck(mul(f(23,100),hi0),m,'strong c');ck(mul(f(17,100),hi0),f(63,1000),'strong d');
ck(div(f(622,1000),f(811,1000)),f(767,1000),'weak T');ck(div(sub(f(54,100),mul(f(17,100),f(1,4))),f(77,100)),f(647,1000),'strong T');
ck(add(sq(f(767,1000)),mul(f(2),sq(f(25,100)))),one,'YY weak');ck(add(sq(f(647,1000)),mul(f(2),sq(f(50,100)))),one,'YY strong');
ck(add(sq(f(767,1000)),mul(f(3),sq(f(25,100)))),sq(f(882,1000)),'XY weak');ck(add(sq(f(647,1000)),mul(f(3),sq(f(43,100)))),sq(f(99,100)),'XY moderate');ck(add(sq(f(647,1000)),mul(f(3),sq(f(50,100)))),sq(f(1082,1000)),'XY strong');
ck(mul(f(736,1000),f(882,1000)),h,'XY weak match');ck(mul(f(736,1000),f(99,100)),add(h,m),'XY moderate match');ck(mul(f(736,1000),f(1082,1000)),add(add(h,mul(m,f(43,100))),mul(m,f(138,100))),'XY strong match');
ck(add(sq(f(49,100)),sq(f(25,100))),f(303,1000),'first axis weak');ck(mul(f(2),sq(f(319,1000))),f(303,1000),'first axis strong');ck(add(one,f(303,1000)),sq(f(117,100)),'first axis products');
const rho=f(651,1000),d=sub(one,mul(f(2),sq(rho))), B2=sub(one,div(f(1,4),sq(rho)));
ck(B2,sq(div(d,add(d,m))),'strict lens threshold');
console.log(n+' exact substitutions PASS');

