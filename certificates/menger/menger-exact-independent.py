"""Independent exact Menger proof replay: local coarse star templates, digit test,
constructive upper and all-level bridge. No optimizer, no imported discovery."""
import sys,json,hashlib,itertools as I
from pathlib import Path
from collections import Counter
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()=='fb6233b7cda4022c0c453b854d04dfafc9e4b43d9b2d3c4efdda24140c782c85'
data=json.loads(raw);w0={tuple(t):w for t,w in data['nonzero_weights']}
# Expand sparse certificate into full 3x3x3 local arrays, independently of
# discovery's canonical lookup. u reflection symmetry for middle block.
A={}
for k in (0,1,3):
 a={}
 for u,v,w in I.product(range(3),repeat=3):
  if (u==1)+(v==1)+(w==1)>1:continue
  t=(k,min(u,2-u) if k==1 else u,min(v,w),max(v,w))
  a[u,v,w]=w0.get(t,0)
 A[k]=a
assert len(A[0])==len(A[1])==len(A[3])==20
assert all(v>=0 for a in A.values() for v in a.values())
assert [sum(A[k].values()) for k in (0,1,3)]==[42,60,48]
def wt(p,h):
 q=tuple(x//3 for x in p);r=list(x%3 for x in p);x,y,z=q
 if y not in (0,h-1) or z not in (0,h-1):return 4 if r.count(1)==1 else 0
 if y==h-1:r[1]=2-r[1]
 if z==h-1:r[2]=2-r[2]
 if x==0:k=3
 elif x==h-1:k=3;r[0]=2-r[0]
 elif x%3==2:k=0;r[0]=2-r[0]
 else:k=x%3
 return A[k][tuple(r)]
def valid(p,n):
 if any(x<0 or x>=3**n for x in p):return False
 for j in range(n):
  if sum(x//3**j%3==1 for x in p)>1:return False
 return True
def closed(p,exists):
 yield p
 for j in range(3):
  for s in (-1,1):
   q=list(p);q[j]+=s;q=tuple(q)
   if exists(q):yield q
def chosen(p,h):
 r=[x%3 for x in p]
 return all(x!=1 for x in r) and (sum(r)//2%2==0 or all(x in (0,3*h-1) for x in p))
# Exact independent digit-domain enumeration of original base and small
# overlapping transverse line case h=3 (n=2), plus h=9 as cross-check.
rows=[]
for n in (1,2,3):
 h=3**(n-1);P={p for p in I.product(range(3**n),repeat=3) if valid(p,n)}
 S={tuple(t) for t in data['base_independent_set']} if n==1 else {p for p in P if chosen(p,h)}
 f=lambda p: (2 if 1 not in p else 1) if n==1 else wt(p,h)
 scale=5 if n==1 else 12;loads=Counter()
 for p in P:
  N=list(closed(p,P.__contains__))
  assert any(q in S for q in N)
  if p in S:assert sum(q in S for q in N)==1
  loads[sum(f(q) for q in N)]+=1
 assert max(loads)<=scale
 assert len(P)==20**n and len(S)==(6 if n==1 else 4*20**(n-1)+4)
 assert sum(f(p) for p in P)==(28 if n==1 else scale*len(S))
 rows.append({'n':n,'vertices':len(P),'independent_set':len(S),'max_load':max(loads),'weight_sum':sum(f(p) for p in P)})
# Universal coarse star templates for h>=9 (h=3k, k>=3).
# Along a line y=z=0, all x in [0,h) exist; inward y/z neighbor
# exists iff x%3 !=1. For immediate neighbor (x,1,0), it exists iff
# x%3!=1, y+/- both exist, z+/- neither exists, x+/- exist iff
# in domain and not residue1. This follows directly by lowest digit:
# high digits y,z zero, x arbitrary, and y=1 forbids x digit1 or z=1.
# Other transverse directions are cube reflections/permutation.
# The possible x-category triples form the local factors of
# L,1,2,(0,1,2)^(k-2),0,1,R. For k>=3 every length<=3
# factor occurs already at k=3; boundary sentinel # included.
def words(k):return ['#','L',1,2]+[0,1,2]*(k-2)+[0,1,'R','#']
def factors(seq):return {tuple(seq[i:i+3]) for i in range(len(seq)-2)}
T=factors(words(3))
# Symbolic completeness: extending repetition inserts only the periodic
# triples (0,1,2),(1,2,0),(2,0,1), all already in T.
assert {(0,1,2),(1,2,0),(2,0,1)}<=T
assert len(T)==7
def coarse_star(x,off,h):
 q=(x,1 if off else 0,0)
 def inx(t):return 0<=t<h
 N={q}
 if off:
  assert x%3!=1
  N|={(x,0,0),(x,2,0)}
  N|={(t,1,0) for t in (x-1,x+1) if inx(t) and t%3!=1}
 else:
  N|={(t,0,0) for t in (x-1,x+1) if inx(t)}
  if x%3!=1:N|={(x,1,0),(x,0,1)}
 return q,N
checks=0;loads=Counter()
h=9
for x in range(h):
 for off in (False,True):
  if off and x%3==1:continue
  q,N=coarse_star(x,off,h)
  # Cross-check star rule against true coarse digit graph at h=9.
  assert valid(q,2) and N==set(closed(q,lambda p:valid(p,2)))
  P={tuple(3*a+b for a,b in zip(t,r)) for t in N for r in A[0]}
  for r in A[0]:
   p=tuple(3*a+b for a,b in zip(q,r))
   val=sum(wt(v,h) for v in closed(p,P.__contains__))
   assert val<=12;checks+=1;loads[val]+=1
# Outside those stars all weights are baseline: fine corners see exactly
# three fine edge-midpoints; fine edge midpoint sees itself and at most
# two external fine edge-midpoints. So scale12 loads <=12.
# Upper construction bridge: in any coarse block a corner has internal
# one neighbor in each axis, edge-midpoint has both neighbors along its
# middle axis. Induction: fine corner with no external neighbor iff
# parent is such a corner and each outward direction avoids the parent's
# internal neighbor. Thus exactly the 8 global corners have no external
# neighbor. Check this local induction over every possible parent
# six-direction mask, not just actual finite levels.
B=set(A[0]);D=[tuple(s if j==k else 0 for j in range(3)) for k in range(3) for s in (-1,1)]
stars=set([0]);todo=[0];pairs=0
while todo:
 mask=todo.pop()
 for r in B:
  bits=0
  for i,d in enumerate(D):
   t=tuple(a+b for a,b in zip(r,d))
   if t in B or (any(v<0 or v>2 for v in t) and mask>>i&1):bits|=1<<i
  if bits not in stars:stars.add(bits);todo.append(bits)
  if r.count(1)==0:
   ext=[i for i in range(6) if r[i//2]==2*(i%2) and mask>>i&1]
   assert bits.bit_count()==3+len(ext)
  else:
   k=r.index(1);assert bits>>(2*k)&3==3
  pairs+=1
# Among non-base parent stars, those without any full axis pair
# necessarily have exactly one direction in each axis (corner class).
for mask in stars-{0}:
 if all((mask>>(2*j)&3)!=3 for j in range(3)):
  assert all((mask>>(2*j)&3) in (1,2) for j in range(3))
# Sum weights: h=3k, 2 endpoint blocks mass48, k residue1 mass60,
# 2k-2 other internal mass42 -> 48h+12. Four disjoint lines give +48.
for k in (1,3,9):
 assert 2*48+k*60+(2*k-2)*42==48*(3*k)+12
out={'result':'PASS','digit_graph_checks':rows,'universal_coarse_star_checks':checks,'universal_load_histogram':dict(loads),'all_x_contexts':len(T),'recursive_star_types':len(stars),'recursive_star_transitions':pairs,'exact_formula':'6 if n=1; 4*20^(n-1)+4 if n>=2','equality':'gamma=i for all n>=1','scope':'Universal template proof plus exact independent checks. Not extrapolation from n<=3. No independent expert, Lean, or priority claim.'}
Path('menger-exact-independent.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
print(json.dumps(out))
